# Charikar 2000, in Lean

A Lean 4 formalization, in progress, of Charikar (2000), "Greedy Approximation Algorithms for Finding Dense Components in a Graph", <https://doi.org/10.1007/3-540-44436-X_10>.

This paper belongs to the hub [lean4-netsci-dense-subgraphs](https://github.com/formal-network-science/lean4-netsci-dense-subgraphs) (Dense subgraphs), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
