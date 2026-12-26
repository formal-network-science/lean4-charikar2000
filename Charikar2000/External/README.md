# The results from prior work

The results of other works that the proofs use, one directory for each source.

| Directory | Result | Where the paper uses it |
| --- | --- | --- |
| [`FredmanTarjan1984/`](FredmanTarjan1984) | a heap with constant amortized time for the improvement of a key, and logarithmic for the deletion of a best item | the running times `O(m + n log n)`, pp. 89 and 94 |

The theorems about the heap are those of
[lean4-nagamochi1992](https://github.com/formal-network-science/lean4-nagamochi1992). The module here runs its
programs on the machine of this repository, and imports the modules that define the machine and the interface
of a priority queue, [`Machine/`](../Machine) and [`Programs/Queue.lean`](../Programs/Queue.lean). It imports
no result of the paper.
