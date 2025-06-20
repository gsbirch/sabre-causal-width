package edu.uky.cs.nil.sabre.prog;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;

import edu.uky.cs.nil.sabre.HeadPlan;
import edu.uky.cs.nil.sabre.Settings;
import edu.uky.cs.nil.sabre.comp.CompiledAction;
import edu.uky.cs.nil.sabre.comp.CompiledFluent;
import edu.uky.cs.nil.sabre.comp.CompiledProblem;
import edu.uky.cs.nil.sabre.logic.Clause;
import edu.uky.cs.nil.sabre.logic.Comparison;
import edu.uky.cs.nil.sabre.logic.Precondition;
import edu.uky.cs.nil.sabre.logic.True;
import edu.uky.cs.nil.sabre.logic.Value;
import edu.uky.cs.nil.sabre.ptree.ProgressionTree;
import edu.uky.cs.nil.sabre.ptree.ProgressionTreeSpace;
import edu.uky.cs.nil.sabre.util.ImmutableSet;
import edu.uky.cs.nil.sabre.util.Worker.Status;

/**
 * The causal width cost heuristic is a heuristic that returns the causal width of a node. 
 * The causal width of a plan is the number of causally unnecessary actions it contains.
 * An action in a node is causally necessary if it satisfies one of two conditions:
 * <p>
 * 1. without the action, the plan is impossible
 * <p>
 * 2. keeping the action in the plan raises a character's utility, or for the author, it raises
 * their utility to at least the desired author's utility
 * @author Gage S. Birchmeier
 */
public class CausalWidthCost implements ProgressionCost {
	
	/**
	 * A {@link ProgressionCostFactory factory} for producing {@link
	 * RepeatedNodeHeuristic causal width cost heuristics}.
	 * 
	 * @author Gage S. Birchmeier
	 */
	public static class Factory implements ProgressionCostFactory {
		
		/** Serial version ID */
		private static final long serialVersionUID = Settings.VERSION_UID;
		
		/**
		 * Constructs a new causal width cost heuristic factory.
		 */
		public Factory() {
		}
		
		@Override
		public String toString() {
			return "Causal Width Cost Factory";
		}

		@Override
		public CausalWidthCost getCost(CompiledProblem problem, Status status) {
			return new CausalWidthCost();
		}
	}
	
	/**
	 * Constructs a new causal width cost heuristic.
	 */
	public CausalWidthCost() {
	}
	
	@Override
	public String toString() {
		return "Causal Width Cost";
	}

	/** A list of all the actions to be examined to determine the causal width */
	List<CompiledAction> actions = new ArrayList<>();
	
	/** A list of nodeIDs that represent a plan. The nodes here can change as the heuristic tests leaving different actions out */
	ArrayList<Long> nodeIDs = new ArrayList<>();
	
	
	@Override
	public <N> double evaluate(ProgressionNode<N> node) {
		
		actions.clear();
		nodeIDs.clear();
		
		ProgressionTreeSpace pts = (ProgressionTreeSpace) node.getSpace();
		ProgressionTree tree = pts.tree;
		long currID = (long) node.getNode();
		long rootID = (long) node.getRoot();
		long beforeID = -1;
		
		// First create the sequence of actions to be used for the heuristic
		// We consider the sequence starting from the current action's root
		// up to the current action
		for (long nodeID = currID; nodeID != rootID && nodeID != beforeID; nodeID = tree.getBefore(nodeID)) {
			// Skip any triggers along the way
			if (tree.getAction(nodeID) != null && tree.getEvent(nodeID) instanceof CompiledAction) {
				actions.add(0, tree.getAction(nodeID));
			}
			beforeID = nodeID;
		}
		
		// Need to add the root action, if there is one
		CompiledAction rootAct = tree.getAction(rootID);
		if (rootAct != null) {
			actions.add(0, rootAct);
			nodeIDs.add(0, tree.getBeforeAction(rootID));
		}
		else {
			nodeIDs.add(0, rootID);
		}
		
		long nodeID = nodeIDs.get(0);
		
		// Get the nodeIDs after each action
		for (int i = 0; i < actions.size(); i++) {
			// find the node that corresponds to applying the next action
			CompiledAction act = actions.get(i);
			nodeID = tree.getAfter(nodeID, act);
			nodeIDs.add(nodeID);
		}
		
		// Test each action for causal necessity
		// If it is not causally necessary, add it to the width
		int count = 0;
		for (int i = 0; i < actions.size(); i++) {
			if (!testActionNecessary(tree, i, node)) {
				count++;
			}
		}
		
		
		return count;
	}
	
	// Returns true if the action at the current index is causually necessary
	// a node is causally necessary if it can't be left out of the plan
	// or if it increases causal width "enough"
	private <N> boolean testActionNecessary(ProgressionTree tree, int index, ProgressionNode<N> node) {
		Value oldUtil = tree.getUtility(nodeIDs.get(nodeIDs.size() - 1));
		
		// prevID represents the state right before the action is taken
		// it is index and not index - 1 because the root is stuck at the front
		long prevID = nodeIDs.get(index);
		
		// special case for the last node
		// simply check if the state before it has a lower utility
		if (index == actions.size() - 1) {
			Value newUtil = tree.getUtility(prevID);
			// If the character is the author, the last action is "unnecessary" if we aren't at the desired utility
			return ((node.getCharacter() == null && node.getUtility(null).compareTo(node.getSearch().getGoal()) >= 0) ||
				// otherwise we want the action to increase utility
				(node.getCharacter() != null && oldUtil.compareTo(newUtil) > 0));
		}

		for (int i = index + 1; i < actions.size(); i++) {
			CompiledAction nextAct = actions.get(i);
			// test of the precondition of the next action still works in with prevID
			if (tree.getValue(prevID, nextAct.precondition).equals(True.TRUE)) {
				// prevID becomes the node ID for taking the nextAction in the previous state
				// initially, this means leaving the initial action out
				// then it means going along the rest of the plan
				prevID = tree.getAfter(prevID, nextAct);
			}
			// first condition: the action is necessary if leaving it out makes the plan impossible
			else {
				return true;
			}
		}
		Value newUtil = tree.getUtility(prevID);
		
		// second condition: the action is necessary if it raises utility
		return (oldUtil.compareTo(newUtil) > 0);
	}
}