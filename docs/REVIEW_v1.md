# Two independent read-only reviews

## Mathematical review

The first reviewer compared the argument with the model, checking the
strict cut convention, removal of the last point, projection by tuple index,
the two orders of the reservoir, minimality over both orientations, empty
and full supports, reversal and strict decrease including an empty follower.
No mathematical gap was identified. The reviewer distinguished the informal
converse of the static criterion from the formal targets.

## Integrity and tests

The second reviewer checked the three seals, seven shared declarations
modulo comments and whitespace, target signatures, module imports and
export names. The reviewer independently checked 12,066 minimum supports.
The initial verifier could report successful checks under python -O,
which erases assertions. It now rejects optimized execution explicitly.
A second computation by counting predecessors now covers all minimizers.
The original 30,096 tests check the first minimizing choice at three
lengths per template. The extra checks include all minima at length 2k+2.
A sixth mutation tests the singleton increasing position at the k=3
threshold. The 89,424 comparisons use two Python implementations of
containment. Neither amounts to evaluating a Lean declaration in Python.

Both reviews were independent of the Colab compilation. They inspected
the original proof sources before the typechecking repairs. The final
kernel and comparator results are recorded separately in the audit.
