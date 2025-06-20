package edu.uky.cs.nil.sabre.prog;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;

import edu.uky.cs.nil.sabre.HeadPlan;
import edu.uky.cs.nil.sabre.Settings;
import edu.uky.cs.nil.sabre.comp.CompiledAction;
import edu.uky.cs.nil.sabre.comp.CompiledFluent;
import edu.uky.cs.nil.sabre.comp.CompiledProblem;
import edu.uky.cs.nil.sabre.logic.Clause;
import edu.uky.cs.nil.sabre.logic.Comparison;
import edu.uky.cs.nil.sabre.logic.Effect;
import edu.uky.cs.nil.sabre.logic.Precondition;
import edu.uky.cs.nil.sabre.logic.Value;
import edu.uky.cs.nil.sabre.ptree.ProgressionTree;
import edu.uky.cs.nil.sabre.ptree.ProgressionTreeSpace;
import edu.uky.cs.nil.sabre.util.ImmutableSet;
import edu.uky.cs.nil.sabre.util.Worker.Status;

/**
 * The duplicate frontier heuristic is a wrapper around a {@link ProgressionCost cost
 * function} that can improve the efficiency of a {@link ProgressionSearch
 * heuristic progression search} by preventing it from expanding plans with 
 * identical intermediate states. If the node has no identical intermediate causal 
 * frontiers, this heuristic passes thru to {@link #parent the heuristic it wraps around}.
 * If there is two frontiers that are identical, this heuristic returns {@link Double#POSITIVE_INFINITY positive
 * infinity}. This prevents the planner from expanding lengthy plans that go in
 * circles before getting anything done.
 * <p>
 * The causal frontier of a state is all of the fluents in it that are different
 * from the inital state. Due to Sabre's beliefs having an infinite theory of mind,
 * we only consider fluents that will be checked as part of an action or trigger
 * precondition, or a utility function.
 * 
 * @author Gage S. Birchmeier
 */
public class DuplicateFrontierHeuristic implements ProgressionCost {
	
	/**
	 * A {@link ProgressionCostFactory factory} for producing {@link
	 * RepeatedNodeHeuristic duplicate frontier heuristics}.
	 * 
	 * @author Gage S. Birchmeier
	 */
	public static class Factory implements ProgressionCostFactory {
		
		/** Serial version ID */
		private static final long serialVersionUID = Settings.VERSION_UID;
		
		/**
		 * The cost function factory that will be used to create the cost
		 * function to be used any time a node does not have duplicate frontiers
		 */
		public final ProgressionCostFactory parent;
		
		/**
		 * Constructs a new duplicate frontier heuristic factory.
		 * 
		 * @param parent a factory to produce the cost function that will be
		 * used any time a node does not have duplicate frontiers
		 */
		public Factory(ProgressionCostFactory parent) {
			this.parent = parent;
		}
		
		@Override
		public String toString() {
			return DuplicateFrontierHeuristic.toString(parent);
		}

		@Override
		public DuplicateFrontierHeuristic getCost(CompiledProblem problem, Status status) {
			return new DuplicateFrontierHeuristic(parent.getCost(problem, status));
		}
	}
	
	private static final String toString(Object parent) {
		return parent + " with duplicate frontier pruning";
	}

	/** The cost function to be used any time a node does not have duplicate frontiers */
	public final ProgressionCost parent;
	
	/**
	 * Constructs a new repeated node heuristic.
	 * 
	 * @param parent the cost function to be used any time a node is not being
	 * repeated
	 */
	public DuplicateFrontierHeuristic(ProgressionCost parent) {
		this.parent = parent;
	}
	
	@Override
	public String toString() {
		return toString(parent);
	}
	
	/** a list of all the actions being considered */
	List<CompiledAction> actions = new ArrayList<>();
	
	/** A list of all the previous causal frontiers seen */
	HashSet<Clause<Precondition>> prevFrontiers = new HashSet<>();	
	
	@Override
	public <N> double evaluate(ProgressionNode<N> node) {
		actions.clear();
		prevFrontiers.clear();
		
		ProgressionTreeSpace pts = (ProgressionTreeSpace) node.getSpace();
		ProgressionTree tree = pts.tree;
		long currID = (long) node.getNode();
		long rootID = (long) node.getRoot();
		long beforeID = -1;
		
		// All of the fluents we will consider to build the causal frontier
		ImmutableSet<CompiledFluent> fluents = tree.problem.fluents;
		
		// First create the sequence of actions to be used for the heuristic
		// We consider the sequence starting from the current action's root
		// up to the current action
		for (long nodeID = currID; nodeID != rootID && nodeID != beforeID; nodeID = tree.getBefore(nodeID)) {
			if (tree.getAction(nodeID) != null && tree.getEvent(nodeID) instanceof CompiledAction) {
				// Skip any triggers along the way
				actions.add(0, tree.getAction(nodeID));
			}
			beforeID = nodeID;
		}
		
		// Need to add the root action, if there is one
		long checkID = rootID;
		CompiledAction rootAct = tree.getAction(rootID);
		if (rootAct != null) {
			actions.add(0, rootAct);
			checkID = tree.getBeforeAction(rootID);
		}
		
		long nodeID = checkID;
		
		// Go through each action to generate its frontier and see if that
		// frontier has been generated before
		for (int i = 0; i < actions.size(); i++) {
			// find the node that corresponds to applying the next action
			CompiledAction act = actions.get(i);
			nodeID = tree.getAfter(nodeID, act);
			
			Clause<Precondition> newFrontier = null;
			// Generate the causal frontier
			for (int j  = 0; j < fluents.size(); j++) {
				CompiledFluent f = fluents.get(j);
				Value oldVal = tree.getValue(checkID, f);
				Value newVal = tree.getValue(nodeID, f);
				// if the value if different than the value in the root, we
				// make a precondition and add it to the new frontier
				if (!oldVal.equals(newVal)) {
					Precondition p = new Precondition(Comparison.EQUAL_TO, f, newVal);
					if (newFrontier == null)
						newFrontier = new Clause<Precondition>(p);
					else
						newFrontier = newFrontier.add(p);
				}
			}
			
			// If the new frontier is empty, nothing is changed from the initial state
			// thus we have a duplicate
			if (newFrontier == null) {
				return Double.POSITIVE_INFINITY;
			}
			
			// If it does not match any previous frontier, we can add it to our list and continue on
			if (!prevFrontiers.add(newFrontier)) {
				return Double.POSITIVE_INFINITY;
			}
		}
		
		// If there was no duplicates, we defer to the parent
		return parent.evaluate(node);
	}
}