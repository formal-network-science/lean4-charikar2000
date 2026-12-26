# The results from prior work

The results of other works that the proofs use, one directory for each source.

| Directory | Result | Where the paper uses it |
| --- | --- | --- |
| [`FredmanTarjan1984/`](FredmanTarjan1984) | a heap with constant amortized time for the improvement of a key, and logarithmic for the deletion of a best item | the running times `O(m + n log n)`, pp. 89 and 94 |

The theorems about the heap are those of [Algorithm Analysis](https://github.com/vltanh/lean4-algorithm-analysis). The
module here runs its programs under a prefix, and imports the interface of a priority queue,
[`Programs/Queue.lean`](../Programs/Queue.lean). It imports no result of the paper.
