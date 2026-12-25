# A minimal set of exceptional points

For k ≥ 3 take n > (k+1)^4. Fix a legal occurrence of p in σ. Give each
point two coordinates counting the occurrence points strictly to its left
and strictly below it. There are at most (k+1)^2 cells. Some cell has
more than k² points. Within it a monotone sequence of length k+1 exists.
Indeed label each point by the maximum lengths of the increasing and
decreasing subsequences ending there within its own cell. Earlier points
in the same cell have strictly smaller labels in at least one coordinate,
by appending the later point. If neither sequence exists the labels in
each cell belong to {1,...,k}², impossible. Even allowing labels 0,...,k
gives the claimed threshold. A selected occurrence point in this sequence
can only be the last point, since any later point would have strictly
larger horizontal count. Discard the last. The remaining k points
compare identically in both coordinates to each occurrence point.

For any subset S of the occurrence, construct a permutation on n labels
by retaining S and filling the remaining n−|S| places with a monotone
block at that cell in the direction found above. Standardize both axes.
Any k-pattern in this permutation occurs in σ. In a selected tuple,
replace the block entries at tuple indices i by reservoir entries i.
This preserves both orders, even if the selection lies entirely in
the block. Hence all constraints given by avoidance of k-patterns hold.

Choose S of least size for which either p or its reverse occurs. The full
occurrence qualifies. Every occurrence of either pattern uses all of S,
since any unused exceptional label may be returned to the block without
changing the selected tuple's two orders. Thus both patterns cannot occur.
Indeed all such tuples have exactly the same exceptional points and
k−|S| points in the same monotone interval, so they have identical order
type. It even suffices to compare the first and last values, whose order
is reversed by reversal. This includes S empty and |S| = k.

In any reversal-invariant position closed downwards under inclusion of
k-pattern sets, the constructed permutation belongs to the position.
Reverse it if necessary to obtain the desired reply avoiding p. These
invariants hold initially and survive deleting a pair of reverse patterns.
Each legal pair strictly shrinks the finite position. Strong induction
therefore gives ReverseStrategyWins. Its constructors supply a move to
a P-position after every first move, proving IsPPosition by induction.

The invariants include every Av_n(F) with F closed under reversal, ruling
out a permanent trap including k = 5. Conversely, if the strategy wins,
one can delete the pairs of any such finite F in turn. Pairs already
absent have no effect, and otherwise legality follows from the strategy.
This proves the static equivalence. Only the sufficient direction is
needed for the two Lean targets.

Source context: Henning Ulfarsson, arXiv:2603.16004, §§2,6. The argument
here minimizes over both orientations after fixing a cell from the actual
witness. It requires no classification of companion patterns.
