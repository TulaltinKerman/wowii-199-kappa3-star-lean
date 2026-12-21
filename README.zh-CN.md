# WOWII #199：点连通度为 3 的诱导四叶星情形

[English](README.md)

本项目用 Lean 证明了 WOWII #199 的一个完整分支：若有限简单图的点连通度为 3，最大诱导树至多有 5 个顶点，且图中含有**诱导四叶星 `K₁,₄`**，则它有哈密顿路径。证明不限制远端分量的数量或大小；远端顶点指星外且与星中各点均不相邻的顶点。

主定理为 [`Wow199.MathlibBridge.conjecture199_kappaThree_star`](WowStar.lean)。Lean 中的条件是 `G.vertexConnectivity = 3`、`G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity` 和 `∃ c l, Wow199.ZeroBridge.IsStar G.Adj c l 4`。结论是 `∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian`，即存在一条恰好经过每个顶点一次的路径。**这不是点连通度为 3 时的完整猜想。** 点连通度为 2 的结果在[独立仓库](https://github.com/TulaltinKerman/wowii-199-kappa2-lean)。

## 复验

安装 Git 和 elan 后，在全新检出的目录运行：

```sh
lake exe cache get
sh verify.sh
```

Lean 和 Mathlib 均固定为 4.34.1。首次验证压缩证书请预留数十分钟。第一条命令下载依赖缓存，第二条构建项目并审计关键定理。验证不需要搜索求解器；修改证书文本后请在新的构建目录中重跑。

## 证明思路

- 四叶星若是支配集，则直接拼接出路径。
- 恰有一个远端分量时，宽网关对将剩余问题化为 3 至 5 段路径的拼接。Lean 重放三份证书中的 96,707 条记录，证明 `Wow199.Packets.noFiniteGap`。分类的完备性以及从拼接方案还原原图路径，也都在 Lean 内证明。
- 有多个远端分量时，或构造端点避开其他远端团的路径覆盖并复用有限定理，或按共享及互补的叶邻接对分类并直接拼出路径。

主定理仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。证书文本是不可信输入；证明不依赖外部求解器的结论，也不使用 `native_decide`。

本项目中的证明构造、形式化与验证工作由 AI 助手完成。原题及复用的 Formal Conjectures 定义另行注明来源，见 [NOTICE](NOTICE) 和 [LICENSE](LICENSE)。
