# 三满数在短根区间中的方差

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Dependencies](https://img.shields.io/badge/Dependencies-Mathlib-informational.svg)](lean/dependencies.json)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/Audit.log)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

[English](README.md) · [英文论文](paper/cubic.pdf) · [中文论文](paper/cubic_zh.pdf) · [复验指南](verify/AGENT_VERIFY_GUIDE.md) · [总仓库](https://github.com/xiao-qiu-qiu/lean4-open-problems/blob/main/README_zh.md)

**三满数**是指每个素因子的立方都整除它的正整数。记 $Q_3(x)$ 为不超过 $x$ 的三满数个数，计入 $1$。本仓证明立方根实平移下两项居中的均值与二阶矩极限，并求出只扣第一项时临界尺度的附加项。[Lean 原生声明](lean/src/CubicSolution.lean)

## 两个极限

令实参数 $T,H$ 同时趋于无穷，固定 $0<a<b$，取 $[a,b]$ 上任意固定实有界变差权 $w$。记

$$
N_H(t)=Q_3((t+H)^3)-Q_3(t^3), \qquad
\Delta_HE(t)=N_H(t)-K_3 H-C_4\big((t+H)^{3/4}-t^{3/4}\big).
$$

**两项居中。** 固定 $\varepsilon>0$，只要最终满足 $H\le T^{7/16-\varepsilon}$，即使 $H$ 任意缓慢地趋于无穷，也有

$$
\begin{aligned}
H^{-3/8}\int_a^b w(u)\Delta_HE(Tu)\,du&\longrightarrow0,\\
H^{-3/4}\int_a^b w(u)(\Delta_HE(Tu))^2\,du&\longrightarrow V_3\int_a^b w(u)\,du .
\end{aligned}
$$

若 $w$ 为概率密度，$\Delta_HE(Tu)$ 的方差渐近于 $V_3H^{3/4}$。上述极限也适用于积分为零的有符号权。

**只扣第一项。** 当 $H/T^{2/5}\to v$，其中 $v\ge0$ 有限，第二项的增量给出

$$
\begin{aligned}
&H^{-3/4}\int_a^b w(u)\left(N_H(Tu)-K_3H\right)^2\,du\\
&\qquad\longrightarrow V_3\int_a^b w(u)\,du
+\frac9{16}C_4^2 v^{5/4}\int_a^b w(u)u^{-1/2}\,du .
\end{aligned}
$$

对概率密度而言，关于 $K_3H$ 的均方包含偏差的平方。令 $F(x)=\{x\}(1-\{x\})$，其中 $\{x\}$ 为小数部分。下列求和下标为正整数，乘积遍历素因子。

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

## 证明路线

1. 每个三满数唯一写成 $m^3d^4c^5$，其中 $d,c$ 互素且平方自由。四次幂底数的连续密度给出 $C_4$，完整对角和中的取整方差产生 $V_3>0$。[计数](lean/src/CubicCount.lean) · [连续扣除](lean/src/CubicContinuous.lean) · [对角极限](lean/src/CubicDiagonal.lean)
2. 小底数用既约比值的对数间距控制非零频差。大底数在三个对数坐标上做傅里叶分析，以有限驻相公式和四个平方根的间距估计证明短和的八阶矩界。[频率配对](lean/src/CubicCross.lean) · [三坐标](lean/src/CubicSpectral.lean) · [驻相](lean/src/CubicStationary.lean) · [间距](lean/src/CubicSqrtSpacing.lean) · [矩估计](lean/src/CubicAllMoments.lean)
3. 对所有前缀区间一致积分，再传递到有界变差权。第二主项增量的一致估计给出临界漂移，也包括 $v=0$。[局部估计](lean/src/CubicLocalLaw.lean) · [权函数](lean/src/CubicPrimitive.lean) · [漂移](lean/src/CubicDrift.lean) · [极限](lean/src/CubicShiftLimit.lean)

矩估计全程使用有限指数和。两个主定理对所有符合条件的实参数路径成立，题面直接使用素因子的立方整除条件。[两条辅助声明](lean/src/CubicConstants.lean)证明级数绝对收敛、$K_3,A_3,V_3>0$、$C_4<0$ 及各被积函数的可积性。

## 离线内核复验

安装官方 Lean 4.36.0 和 Python 3.10 或以上版本。下载对应 Release 的跨平台内核包，校验压缩包摘要。解压后在根目录运行下列命令。

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

**[CubefullVariance-4.36.0-kernel.zip](https://github.com/xiao-qiu-qiu/cubefull-variance-lean/releases/tag/v1.0.0)** · 77.47 MB · Mathlib

- 压缩包 SHA-256 为 `0c966eceed92f7c9e791258906897a6ae5f3ba59b2b12d3f8c6bc4448fea018b`。
- 审计覆盖 158 个本地模块和 4 个原生目标，导出闭包含 47,648 条定理记录。传递公理为 `Classical.choice, Quot.sound, propext`。
- [类型与公理](lean/Audit.log) · [源码构建](lean/README.md) · [解压后回放](lean/extracted-replay.log)

脚本核对摘要、定理和公理清单，在空工作目录中清除 `LEAN_PATH` 后调用 `leanchecker --from-export`。成功时输出 `Lean default kernel accepts the solution` 和 `leanchecker exit 0`。

## 贡献说明

人类负责选题和组织。本仓新增的数学推导、Lean 形式化、论文与复验工具主要由人工智能系统完成。引用的定理、已有构造和外部源码的贡献归各自作者。复验记录来自本项目的本地运行。
