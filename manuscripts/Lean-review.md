# 本地 Lean 复核记录

Lean 4.33.1，Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。逐模块核对警告视作错误的编译记录、退出码和源码 SHA-256。AuditExtensions 导入 35 个论文补充模块，对 261 条 theorem 或 lemma 声明检查公理依赖，仅允许 propext、Classical.choice、Quot.sound。此数包含辅助引理。

独立检查 KernelCheck0–16 逐模块遍历 Lean 导入环境的 theorem 条目，包含私有定理、自动生成的辅助声明、第三方 PNT 模块和不同项目中重复出现的声明。86 个输入模块共检查 5302 个条目，拒绝模块中声明的新公理，并逐条核验传递公理依赖。此数不表示独立数学结果数。补充源码中按行索引的 theorem 和 lemma 共 312 条。

逐项入口见 [证明对照表](Proof-map.md)。本轮新增 PaperVariation、PaperRegions、PaperSharp、PaperInterval、PaperExamples、PaperTrees、PaperFigures，分别由 KernelCheck11 至 16 分组核验。旧模块沿用散列匹配的编译记录，未全量清空缓存重建。

## 本版证明路线

- 紧性使用有限球覆盖及带附加坐标的联合弱收敛。PaperAttain.direct_method 直接证明极小者存在，无需调用原工程的尾部替换存在性定理。严格负型改为高斯投影证明。
- 一维分位数恒等式、方差控制二阶矩、密度比较和等号条件分别由 PaperLine 与原一维工程覆盖。
- 二维改用正则化势的斜率 1 界。三维通过任意厚度球壳得到 4/3。四维用多项式逼近证明球面高度分布，结合修正弦界证明 0.879 过渡估计。三维和四维使用原工程的具体欧氏空间模型，二维使用复平面。
- 原稿的单纯形抽样、一致可积证明、平面更强弦界、四维边界导数和加权填充证明已替换，未核证原稿这些推导的每一步。球均值公式在本版改为交叠体积积分和单点缩放，按实际几何量核验。部分辅助结论可能采用等价的不同表述。

## 稿件与源码对应关系

模块均见 Lean-review.zip 的 audit 目录，命令和输出见 logs。原始快照见各稿 Lean-snapshot.zip。另含 [后续公开版本](https://github.com/YOUTH368/wowii-solved-problems/tree/fbcbff3250f9da87ffb37dcb782a7266f9bcd812) 的五维、七维及至少三十三维证明。此表记录命题级对应关系，不能据此推断英文稿逐行等价。

稿件 | 论证 | 模块
---|---|---
超图 | 单圈、多个独立圈、零权条件与实现全集 | RegsHyperSwitch、RegsHyperSwitchFamily、HyperCycles、HyperCube、HyperWeights、HyperForce、HyperTable
超图 | 路径、补点、孤立点与预算 | HyperPaths、HyperPadding、HyperIsolates、HyperBudget、HyperPatterns、HyperMain
超图 | 抵消、固定三分割与共度 | HyperCancellation、HyperTrades、HyperParts、HyperStrict、HyperConsequences
毛毛虫树 | 有限界、反射、标尺 | REGSCaterpillarTwins、TreesLower、TreesUpper、TreesCoefficients
毛毛虫树 | Ruzsa 构造、素数定理、极限系数 | TreesRuzsa、PNT 系列、TreesPrimes、TreesExtremal、TreesLimits
毛毛虫树 | 重复差与重叶分布 | TreesStructure、TreesReal
距离方差 shell.tex | 紧性、极限与存在性 | PaperCompact.joint_lsc、extract，PaperAttain.expand_cost、direct_method
距离方差 shell.tex | 旋转不变性、球壳分类 | Steinerberger28Shell、BandBase
距离方差 shell.tex | 分位数、二阶矩与等号 | PaperLine.quantile_identity、variance_controls_moment、moment_bound 及 Steinerberger28LineExtended
距离方差 ball.tex | 从概率测度假设推出严格比较 | PaperTwo、PaperThree、PaperFour 的 strict_comparison，PaperSphere.exact_mean 与 VarianceComparison
距离方差 ball.tex | 两球交叠积分、边界与体均值、显式 Gamma 公式 | Positive 中的 VarianceDGeFive.unit_ball_mean_gamma、PaperBoundary.endpoint、explicit_q
距离方差 ball.tex | 修订稿表中三个维数的 H 下界和 L 上界 | PaperCuts.planar、three、four。VarianceNumerics 保留旧版的部分有理数检查，复核新表时以 PaperCuts 为准
距离方差 hole.tex | 正内半径、解析阈值和几何量直接比较 | Positive、VarianceThreshold、VarianceGamma、PaperBoundary.actual_threshold
距离方差 hole.tex | 一元极小值、接触条件、球面积分及体积缩放 | VarianceRadius、VarianceEndpoint、VarianceScalar、VariancePolar、VarianceScale
距离方差独立引用 | 五、七、至少三十三维 | ExactFive、Dim7Borel、UniqueDGe33Borel 及其依赖。七维使用指定欧氏乘积空间

## 编译清单

源文件 | 结果 | 秒 | SHA-256 前 12 位 | 检查的定理条目
---|---|---:|---|---:
AuditExtensions | 通过 | 29.5 | 5dbad0700bf9 | 0
BandBase | 通过 | 121.2 | e8a2ba8d268e | 218
Dim7AngularMean | 通过 | 48.9 | 8f148a92d3de | 31
Dim7Borel | 通过 | 39.3 | a359fb3627e3 | 13
Dim7Normalized | 通过 | 36.0 | 635108217eb8 | 24
Dim7Scalar | 通过 | 35.0 | c31dcf16611f | 89
Dim7SphereHeight | 通过 | 41.2 | e2ed21a995e6 | 32
ExactFive | 通过 | 208.5 | 879de9d001fd | 423
GeFiveAll | 通过 | 114.6 | b6a6a2f900c1 | 139
HyperBudget | 通过 | 14.2 | 7c0eb4a3bb51 | 24
HyperCancellation | 通过 | 17.2 | 8b3532e2edb8 | 22
HyperConsequences | 通过 | 14.2 | 4d52d8fb158d | 16
HyperCube | 通过 | 16.8 | 14a7831242d2 | 41
HyperCycles | 通过 | 23.3 | 235205f0db32 | 158
HyperForce | 通过 | 14.8 | e48fd46461f3 | 8
HyperIsolates | 通过 | 15.0 | beb4706a15c0 | 13
HyperMain | 通过 | 13.9 | e85e94976145 | 7
HyperPadding | 通过 | 18.5 | 5e31b6ff7c2b | 67
HyperParts | 通过 | 14.9 | 15d3122bdeb5 | 16
HyperPaths | 通过 | 16.9 | f98b773d6db7 | 13
HyperPatterns | 通过 | 14.3 | 311062edd9b6 | 8
HyperStrict | 通过 | 17.3 | a70e0766985b | 26
HyperTable | 通过 | 17.7 | ae51d1e3b6a2 | 5
HyperTrades | 通过 | 18.4 | 0006a979457d | 12
HyperWeights | 通过 | 14.9 | 4073013fd43e | 38
KernelCheck0 | 通过 | 26.1 | 799d7d2e497d | 检查程序
KernelCheck1 | 通过 | 17.6 | 4eeab8cd3883 | 检查程序
KernelCheck10 | 通过 | 26.1 | 33eef59d32ba | 检查程序
KernelCheck11 | 通过 | 21.6 | 4d094cf94181 | 检查程序
KernelCheck12 | 通过 | 30.5 | edf14bc92e25 | 检查程序
KernelCheck13 | 通过 | 27.5 | f0470324d081 | 检查程序
KernelCheck14 | 通过 | 47.5 | eaf6aeba4045 | 检查程序
KernelCheck15 | 通过 | 24.0 | 5dc6fc0fba88 | 检查程序
KernelCheck16 | 通过 | 18.8 | efdac4fe5d0e | 检查程序
KernelCheck2 | 通过 | 26.7 | 41036ff6a717 | 检查程序
KernelCheck3 | 通过 | 33.5 | ffc3ddad896d | 检查程序
KernelCheck4 | 通过 | 27.1 | 00a00ad98282 | 检查程序
KernelCheck5 | 通过 | 33.7 | 6222b19c6c02 | 检查程序
KernelCheck6 | 通过 | 27.1 | b2226ce76aac | 检查程序
KernelCheck7 | 通过 | 26.7 | b346cd0990d9 | 检查程序
KernelCheck8 | 通过 | 26.4 | ce06d8e4cf99 | 检查程序
KernelCheck9 | 通过 | 16.7 | 5b2cede3935b | 检查程序
PaperAttain | 通过 | 24.3 | 9fbdfe7bea2d | 2
PaperBoundary | 通过 | 25.2 | 172e9a4f809b | 27
PaperCompact | 通过 | 29.0 | ba6e92c30131 | 2
PaperCuts | 通过 | 15.1 | 85a25a1b2ef3 | 6
PaperExamples | 通过 | 16.6 | 729f4b732e93 | 14
PaperFigures | 通过 | 16.1 | e71f0bee7f8b | 5
PaperFour | 通过 | 25.2 | e83d0954f37b | 2
PaperInterval | 通过 | 16.4 | 9c8f4cc609e2 | 2
PaperLine | 通过 | 16.0 | eecde80539ff | 9
PaperRegions | 通过 | 28.6 | 5ad16e4dbecc | 5
PaperSharp | 通过 | 30.1 | 9fe05dba6c1d | 2
PaperSphere | 通过 | 27.3 | 7a28cd636020 | 5
PaperThree | 通过 | 30.2 | 7d62fadcceff | 5
PaperTrees | 通过 | 17.2 | e200f4beae53 | 5
PaperTwo | 通过 | 27.9 | e7ef339dfebf | 5
PaperVariation | 通过 | 29.2 | a7f89c74f102 | 3
PNTAsymptotics | 通过 | 12.9 | 5bb6400573c0 | 5
PNTBasic | 通过 | 12.2 | b92c553f222a | 1
PNTConsequences | 通过 | 18.0 | 56ef5855f7c6 | 32
PNTDefs | 通过 | 15.4 | a0d30aaba30f | 11
PNTFourier | 通过 | 17.2 | 0f4e84abfc7e | 42
PNTSmoothExistence | 通过 | 17.8 | 8eed13bf3123 | 34
PNTSobolev | 通过 | 35.8 | b5614b631e66 | 77
PNTSupport | 通过 | 14.7 | 0f8896817655 | 2
PNTWiener | 通过 | 36.6 | ebfdb11e412c | 390
Positive | 通过 | 80.2 | b6a6a2f900c1 | 139
REGSCaterpillarTwins | 通过 | 42.0 | 4f23c38a604f | 185
RegsHyperSwitch | 通过 | 40.6 | 9b7c1ddd30ad | 73
RegsHyperSwitchFamily | 通过 | 24.1 | 2b4140adfddb | 273
Steinerberger28Dim3 | 通过 | 86.8 | c0763bf061e3 | 354
Steinerberger28Dim4 | 通过 | 166.4 | e97006c4ceda | 586
Steinerberger28Dim5 | 通过 | 104.9 | 54675c97ff65 | 343
Steinerberger28LineExtended | 通过 | 20.4 | d6cfd2729d92 | 61
Steinerberger28Planar | 通过 | 91.0 | ec5226ac3969 | 434
Steinerberger28Shell | 通过 | 71.1 | ae295a973e76 | 234
TreesCoefficients | 通过 | 19.5 | a1b4773ed5c6 | 11
TreesExtremal | 通过 | 21.5 | 770b23261c14 | 12
TreesLimits | 通过 | 16.1 | c51411b0a270 | 9
TreesLower | 通过 | 20.5 | 11a136b85438 | 46
TreesPrimes | 通过 | 16.3 | 3298d34b4060 | 9
TreesReal | 通过 | 20.9 | d9470adc2cb8 | 5
TreesRuzsa | 通过 | 16.5 | 15de1f0458d7 | 4
TreesStructure | 通过 | 15.6 | 4af5eaa5969e | 10
TreesUpper | 通过 | 17.4 | 7ce0a9007e84 | 31
UniqueDGe33Borel | 通过 | 29.0 | 2c4c6a46b25f | 9
UniqueDGe33Final | 通过 | 42.7 | fab9c8baddc6 | 26
UniqueDGe33Thick | 通过 | 69.8 | b6bfc3675b4c | 69
UniqueMomentBase | 通过 | 91.6 | 88fbdc2df8f3 | 76
UniqueSphereIsotropy | 通过 | 33.6 | a84cd806f2e1 | 11
UniqueThinGeometric | 通过 | 41.1 | 76bf905eb72d | 22
UniqueVerifiedCoupledGamma | 通过 | 38.5 | e52f1dd9c3c7 | 31
VarianceComparison | 通过 | 20.3 | 8c3a85342071 | 26
VarianceEndpoint | 通过 | 26.3 | e1dc2ff0f6a4 | 3
VarianceFill | 通过 | 17.4 | b1ff930b1b47 | 1
VarianceGamma | 通过 | 31.5 | 938ce470d8b2 | 11
VarianceNumerics | 通过 | 4.1 | 54f15a817d2e | 5
VariancePolar | 通过 | 35.4 | 548667be54ad | 5
VarianceRadius | 通过 | 29.0 | ca2152982836 | 22
VarianceScalar | 通过 | 27.8 | ddf48ed5690d | 13
VarianceScale | 通过 | 81.0 | e5f184b49cfa | 5
VarianceThreshold | 通过 | 17.3 | e3cfd1a47a32 | 12
