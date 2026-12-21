# The variance of cube-full numbers in short root intervals

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Dependencies](https://img.shields.io/badge/Dependencies-Mathlib-informational.svg)](lean/dependencies.json)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/Audit.log)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

[中文说明](README_zh.md) · [English paper](paper/cubic.pdf) · [Chinese paper](paper/cubic_zh.pdf) · [Verification guide](verify/AGENT_VERIFY_GUIDE.md) · [Project index](https://github.com/xiao-qiu-qiu/lean4-open-problems)

A positive integer is **cube-full** if the cube of every prime factor also divides it. Write $Q_3(x)$ for the count up to $x$, including $1$. We determine the first two moments of a real cube-root increment after subtraction of two main terms and calculate the correction for one-term centering at the critical length. [Native Lean statements](lean/src/CubicSolution.lean)

## The two limits

Let $T,H$ be real parameters tending to infinity. Fix $0<a<b$ and a real function $w$ of bounded variation on $[a,b]$. Set

$$
N_H(t)=Q_3((t+H)^3)-Q_3(t^3), \qquad
\Delta_HE(t)=N_H(t)-K_3 H-C_4\big((t+H)^{3/4}-t^{3/4}\big).
$$

**Two-term centering.** For any fixed $\varepsilon>0$, assume $H\le T^{7/16-\varepsilon}$ eventually. The theorem permits arbitrarily slow growth of $H$.

$$
\begin{aligned}
H^{-3/8}\int_a^b w(u)\Delta_HE(Tu)\,du&\longrightarrow0,\\
H^{-3/4}\int_a^b w(u)(\Delta_HE(Tu))^2\,du&\longrightarrow V_3\int_a^b w(u)\,du .
\end{aligned}
$$

If $w$ is a probability density, the variance of $\Delta_HE(Tu)$ is asymptotic to $V_3H^{3/4}$. The limit statements also cover signed weights with integral zero.

**One-term centering.** If $H/T^{2/5}\to v$ for a finite $v\ge0$, the change in the secondary term gives

$$
\begin{aligned}
&H^{-3/4}\int_a^b w(u)\left(N_H(Tu)-K_3H\right)^2\,du\\
&\qquad\longrightarrow V_3\int_a^b w(u)\,du
+\frac9{16}C_4^2 v^{5/4}\int_a^b w(u)u^{-1/2}\,du .
\end{aligned}
$$

For a probability density the mean square about $K_3H$ includes the squared bias. Here $F(x)=\{x\}(1-\{x\})$ with $\{x\}$ the fractional part of $x$. The sums below are over positive integers and the product is over prime divisors.

$$
\begin{aligned}
K_3&=\sum_{d,c}\frac{\mu^2(d)\mu^2(c)\mathbf1_{(d,c)=1}}{d^{4/3}c^{5/3}},
&
A_3&=\frac1{\zeta(2)}\sum_c\frac{\mu^2(c)}{c^{5/4}}\prod_{p\mid c}\frac{p}{p+1},\\
C_4&=\zeta(3/4)A_3,
&
V_3&=A_3\int_0^\infty F(x^{-4/3})\,dx .
\end{aligned}
$$

## Proof map

1. Every cube-full integer has a unique expression $m^3d^4c^5$ with coprime squarefree $d,c$. The continuous density in the fourth-power coordinate accounts for $C_4$. The rounding variance on the full diagonal gives $V_3>0$. [Counting](lean/src/CubicCount.lean) · [Subtraction](lean/src/CubicContinuous.lean) · [Diagonal](lean/src/CubicDiagonal.lean)
2. On the small bases, logarithms of reduced ratios separate the nonzero frequency gaps. The large boxes use Fourier analysis in three logarithmic coordinates. A finite stationary phase formula and a spacing estimate for four square roots give the short eighth moment. [Frequency pairs](lean/src/CubicCross.lean) · [Three coordinates](lean/src/CubicSpectral.lean) · [Stationary phase](lean/src/CubicStationary.lean) · [Spacing](lean/src/CubicSqrtSpacing.lean) · [Moments](lean/src/CubicAllMoments.lean)
3. Integrate the resulting bounds over all initial subintervals, then pass to BV weights. A uniform estimate for the secondary increment yields the critical drift, including $v=0$. [Local law](lean/src/CubicLocalLaw.lean) · [Weights](lean/src/CubicPrimitive.lean) · [Drift](lean/src/CubicDrift.lean) · [Limit](lean/src/CubicShiftLimit.lean)

The proof uses finite exponential sums throughout the moment estimates. The public statements quantify over all paths of the real parameters and include the original prime-cube divisibility test. The two [supporting statements](lean/src/CubicConstants.lean) establish absolute convergence, the signs $K_3,A_3,V_3>0$ and $C_4<0$, and integrability.

## Offline kernel replay

Install official Lean 4.36.0 and Python 3.10 or later. Download the binary-free kernel bundle from the tagged release, check the archive digest and run this command at the extracted root.

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

**[CubefullVariance-4.36.0-kernel.zip](https://github.com/xiao-qiu-qiu/cubefull-variance-lean/releases/tag/v1.0.0)** · 77.47 MB · Mathlib

- Archive SHA-256 is `0c966eceed92f7c9e791258906897a6ae5f3ba59b2b12d3f8c6bc4448fea018b`.
- The audit covers 158 local modules and 4 native targets. The export contains 47,648 theorem entries. Its axioms are `Classical.choice, Quot.sound, propext`.
- [Statement and axiom audit](lean/Audit.log) · [Source build](lean/README.md) · [Extracted replay](lean/extracted-replay.log)

The script checks the digest, theorems and axioms and runs `leanchecker --from-export` in an empty working directory with `LEAN_PATH` unset. Successful replay prints `Lean default kernel accepts the solution` and `leanchecker exit 0`.

## Contributions

The new arguments, Lean formalization, manuscripts and verification tooling were developed primarily by AI systems under human direction. The cited results, earlier constructions and imported source code belong to their respective contributors. The verification logs record local runs by this project.
