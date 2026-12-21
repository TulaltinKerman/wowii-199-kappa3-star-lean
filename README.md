# WOWII #199, connectivity three: the induced four-leaf star case

[简体中文](README.zh-CN.md)

This Lean development proves the following case of WOWII #199: a finite simple graph of vertex connectivity three whose largest induced tree has at most five vertices has a Hamiltonian path **if it contains an induced `K₁,₄`**. The theorem does not restrict the number or size of components with no contact with the star.

The entry point is [`Wow199.MathlibBridge.conjecture199_kappaThree_star`](WowStar.lean). The hypotheses in Lean are `G.vertexConnectivity = 3`, `G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity`, and `∃ c l, Wow199.ZeroBridge.IsStar G.Adj c l 4`. The conclusion is `∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian`: the walk visits every vertex exactly once. This repository **does not prove the full connectivity-three conjecture**. The earlier connectivity-two result lives in a [separate repository](https://github.com/TulaltinKerman/wowii-199-kappa2-lean).

## Reproduce the proof

With Git and elan installed, run the following from a fresh checkout:

```sh
lake exe cache get
sh verify.sh
```

Lean and Mathlib are pinned to 4.34.1. Allow tens of minutes for the compressed certificates. The first command downloads dependency caches, and the second builds the project and audits key declarations. No search solver is needed. Use a fresh build directory after changing certificate text.

## Proof outline

- A dominating star is handled directly.
- For one remote component, a wide gateway pair reduces the remaining path cover to three to five pieces. The three certificate files replay 96,707 resolution steps and test records in Lean, proving `Wow199.Packets.noFiniteGap`. Coverage and reconstruction of real graph paths are proved in Lean.
- For multiple remote components, the proof either reuses the finite theorem with a path cover whose ends stay outside the other remote cliques, or classifies the common and complementary pairs of leaf contacts and constructs the spanning path directly.

The main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. Certificate data is untrusted input; no theorem relies on the output of an external solver or on `native_decide`.

AI assistants carried out the proof construction, formalization and verification. The original problem and reused Formal Conjectures definitions are credited separately; see [NOTICE](NOTICE) and [LICENSE](LICENSE).
