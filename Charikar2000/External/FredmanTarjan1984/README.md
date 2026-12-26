# A heap: Fredman and Tarjan 1984

Michael L. Fredman and Robert E. Tarjan, "Fibonacci heaps and their uses in improved network optimization
algorithms", Journal of the ACM 34 (1987) 596–615, <https://doi.org/10.1145/28869.28874>, first presented at
FOCS 1984. The paper names the structure without a reference, for the running time `O(m + n log n)` of its
greedy algorithms (pp. 89 and 94).

What it uses is the amortized times of the operations: constant for the insertion of an item and for the
improvement of a key, and logarithmic for the deletion of a best item. The greedy algorithms delete a vertex
of least degree and lower the degrees of its neighbors, so that the key of a vertex is the opposite of its
degree, and a best item is one with the largest key.

| Operation | In lean4-nagamochi1992 | Here |
| --- | --- | --- |
| an empty heap, in time linear in the number of nodes that can be created | `heapInit_spec` | `Queue.init_spec` |
| the insertion of an item, in constant amortized time | `heapInsert_spec` | `Queue.insert_spec` |
| the increase of a key, in constant amortized time | `heapIncrease_spec` | `Queue.increase_spec` |
| the deletion of an item of largest key, in logarithmic amortized time | `heapDeleteMax_spec` | `Queue.deleteMax_spec` |

The theorems are those of `Nagamochi1992.External.FredmanTarjan1984` in
[lean4-nagamochi1992](https://github.com/formal-network-science/lean4-nagamochi1992), about programs of its
machine. [`Heap.lean`](Heap.lean) runs these programs on the machine of this repository, with a prefix before
the names of their registers and arrays, so that an algorithm can have several heaps. The result,
`heapQueue p`, is one of the two instances of the interface [`Queue`](../../Programs/Queue.lean#L67) of
[`Programs/Queue.lean`](../../Programs/Queue.lean).

The argument that proves the theorems is not that of the source: the programs implement the hollow heap of
Thomas Dueholm Hansen, Haim Kaplan, Robert E. Tarjan and Uri Zwick, "Hollow heaps", ACM Transactions on
Algorithms 13 (2017) 42, <https://doi.org/10.1145/3093240>. The README of the source's directory in
lean4-nagamochi1992 describes it.
