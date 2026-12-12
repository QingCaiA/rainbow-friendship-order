# 查新报告与优先权说明

**检索日期为 2026 年 12 月 12 日。** 主定理编译后按完整下界及其等价表述再次检索。这里把数学结果、证明方法和 Lean 形式化分开比较。未发现可确认的同等先例，无法据此证明全球首创。本文未经同行评审。

## 1　原题、公开时间与模型

本次查到的最早明确覆盖这个分支的公开提问是 [Jun Yan 在 Warwick 的报告，2023 年 5 月 19 日，第 4、30、31 页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)。末页问到所有退化度为二的图。报告封面给的是报告日期，幻灯片的实际上传日未核实。没有找到单列三叶风车的更早题号或首次提问日期。

[Wu 与 Yan，2023 年 9 月 11 日提交](https://arxiv.org/abs/2309.05606)的预印本第 1 页和[第 2 页定义 1.3、问题 1.5、定理 1.9](https://arxiv.org/pdf/2309.05606v1#page=2)给出书面版本。对固定图 $H$ 和正整数 $k$，求最小 $N$，使每个 $n\ge N$、每个总和为 $\binom n2$ 的非负整数有序向量都有一种恰好实现配额且不含彩虹 $H$ 的完全图边染色。允许零配额。拷贝只需为子图，整个拷贝的边颜色两两不同。

定理 1.9 给出退化度二情形的线性下界和 $k^{3/2}/\sqrt{\log k}$ 量级上界。引理 1.4 的包含关系只能把三角形的上界传给含三角形的图。由小风车的下界推大风车下界会把不等号方向用反。报告的最后一页也没有猜测整个退化度二类取同一阶。

## 2　最接近的同模型结果

| 日期与原始来源 | 已有进展 | 本文的区别 |
|---|---|---|
| [Gyárfás 等，2019 年 3 月 11 日起](https://arxiv.org/abs/1903.04380)，[初稿问题 5](https://arxiv.org/pdf/1903.04380v1#page=2)，[第二版定理 5](https://arxiv.org/pdf/1903.04380v2#page=3) | 研究三角形情形的配额可实现性与最终阈值。版本间作者及结果有变化 | 只涉及 $F_1$ |
| [Feffer、Fu、Yan，2019 年 10 月 30 日，2020 年 8 月 22 日修订](https://arxiv.org/pdf/1910.13623v2#page=3) | 将三角形上下界改进到 $k^{3/2}/\log k$ 和 $k^{3/2}$ 的量级，使用切割构造和障碍向量 | 没有强迫多片共心三角形 |
| [Yan，2023 年 3 月 19 日](https://arxiv.org/abs/2303.10748)，[Wu–Yan 第 4、5 节](https://arxiv.org/pdf/2309.05606v1#page=7) | 三角形的匹配阶。单作者稿后来撤回并并入合著稿。切割构造已给出此处所需上界的阶 | 本文继承上界和两组配额的思路 |
| [QingCaiA，2026 年 12 月 12 日，循环图项目 f1f600d](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) | 有环伪森林，允许多个分量分别有环 | 不能要求多个环共用一个中心 |
| [QingCaiA，同日，风车项目 45f0090](https://github.com/QingCaiA/rainbow-windmill-budgets/blob/45f0090aa2c9331c2f289942dd245c82855d8043/Rainbow/Results.lean#L51) | 蝴蝶图 $F_2$ 已有匹配阶。对一般风车给出 $k^{4/3}$ 下界及已知阶上界。[旧有限估计](https://github.com/QingCaiA/rainbow-windmill-budgets/blob/45f0090aa2c9331c2f289942dd245c82855d8043/PROOF.md#4-more-blades) 要求 $An\le b^3$ 和 $n^2\le b^3$ | 本文在 $b\le A\le b^2$ 和 $n^2\le b^3$ 下允许任意 $An$，计入 $A(1+\ln n)$，使三叶及任意固定更多叶的下界达到已知上界的阶 |

旧蝴蝶图估计没有 $n^2\le b^3$ 这一条件，本文不主张逐项改进它。没有找到多篇专门尝试三叶风车配额下界的独立论文。上表如实区分同一系列工作和外部先例。

## 3　容易混淆的更强或相邻命题

| 原始来源，日期均取首次提交 | 核查到的差别 |
|---|---|
| [Liu、Lu、Luo，2024-11-13，定理 1](https://arxiv.org/pdf/2411.08475v2#page=3)、[Lu、Luo、Ma，2025-07-17，定理 1](https://arxiv.org/pdf/2507.13165v1#page=3)、[Li、Zheng，2026-08-30](https://arxiv.org/abs/2608.29525) | 友谊图、相交团、悬挂图的反拉姆齐数。全图用色数给定，边数分布可任意变化。本文要找特定配额迫使所有实现含风车。文献还分别采用最大可避免色数和最小强迫色数两种约定 |
| [Chen、Ning，2023-02-02，定理 4 及第 4.2 节](https://arxiv.org/pdf/2302.00851v1#page=4) | 对最小颜色度有约一半顶点数的下限，每个三角形单独彩虹。本文没有局部均衡条件，所有叶片之间也必须异色 |
| [Sudakov、Volec，2015-04-23，第三版定理 7](https://arxiv.org/pdf/1504.06176v3#page=3) | 固定目标补孤立点后，对全局每色边数要求线性量级上限。本文的较大色类容许约 $n^2/k$，可超过任意固定倍的 $n$ |
| [Maezawa、Saito，2025-02-02，定理 4](https://arxiv.org/pdf/2502.00667#page=8) | 比较高用色数下两种彩虹禁图的蕴含，给出圈空间维数的必要条件。没有给出本文所用的向量 |
| [Grebennikov、Mattos、Szabó，2025-03-21，第三版 2026-10-30](https://arxiv.org/abs/2503.17334) | almost Gallai 着眼于禁止共边的彩虹团及计数。风车是共点，全体边同时异色 |
| [Hou、Xiong，2026-05-31](https://arxiv.org/abs/2606.00976) | 彩虹 Turán 数要求宿主为正常边染色，优化宿主边数。本文允许同色星 |
| [Cao、Lu、Zhang，2026-08-05](https://arxiv.org/abs/2608.04845)、[Qiu 等，2026-09-28](https://arxiv.org/abs/2609.34898) | 分别研究随机图上禁彩虹染色的熵和广义友谊图的彩虹饱和数。都没有逐色全图边数的最终普适量词 |

## 4　证明方法与形式化

已有方法包括固定中心取极大不交族、短列表、星形邻域计数、两档配额和二叉切割。Chen–Ning 第 4.2 节已有固定中心对边图的匹配分析。较早的 [Erdős 811 Lean 代码](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/lean/Erdos811/TwoK3Bowtie.lean#L2715)已用中心处颜色三元组相交的技巧，但其 [BalancedColoring](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/lean/Erdos811/Core.lean#L30) 要求每一点每种颜色的度都一样。本文不把上述技巧单独列为创新。

本次未查到以下组合的早期出处。以叶端没有列出星色的最大星定义高度，按高度分层，用每个目标的入边数控制跨层损失，再对同一外部顶点所观察到的内部有序对作加权平均，控制双重标记或小色的边。该步把一次跨层平方估计与一次层内平方估计结合，只需一个对数因子。详见[证明第 3 至 6 节](PROOF.md)。

本次逐项检查了 Google DeepMind 的 [Wu–Yan 项目](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)。已有[退化度二上界](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean#L1408)和[三角形阶](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Triangle.lean#L758)。上述第三方代码只作源码对照。本文重放的是自身库及复用的 QingCaiA 代码，未将这些外部项目作为证明前提。没有查到一般固定风车匹配下界的其他 Lean 证明，不能排除其他形式系统或尚未被收录的版本。

## 5　检索记录与局限

- 检索网页、作者主页、arXiv 摘要及全文、MathOverflow、GitHub 公开源码，也从 Wu–Yan 参考文献向前追溯，并按题名和 arXiv 编号查找后续引用。关键词包含 `rainbow H-free`、`g(H,k)`、`prescribed colour distribution`、`class sizes`、`multiplicities`、`globally bounded`、`small colours`、`anti-Ramsey`、`Gallai`、`friendship`、`windmill`、`fan`、`bowtie`、`butterfly`、`cactus`、`suspension`、`intersecting cliques`、`rainbow triangles sharing one vertex`，以及美式拼法和中文同义词。
- GitHub 代码搜索用 `extension:lean` 复查按语言筛选的漏项。`rainbowColorThreshold` 返回 5 个文件，`"rainbow H-free" "distribution"` 返回 6 个，均来自上述 Wu–Yan 项目。`"rainbow" "friendship graph"` 的单个 [Lean 命中](https://github.com/vjdad4m/maths/blob/ae9176f33ce495d45ce12312c7a3d6e54163d239/autographforge-friendship/Friendship.lean#L443) 是顶点标号支配参数。`"rainbow" "bowtie"` 有 13 个结果，抽查到 #811。用 `extension:tex` 搜友谊图和风车也得到[图分解材料](https://github.com/boonsuan/tools/blob/c44011ee67af6cc9c15084e7b0faa37ee295dbcf/tools.tex)及[两片风车的提及](https://github.com/AlexenderSokolov/cross-theory-formal-database/blob/3b9207c03d9dc146f393f68bcb683bbc4583979a/editable-corpus/sources/177294/source0.tex)，未识别出同等定理。检索命中数只描述当时的索引。
- OpenAlex 的被引作品接口和 Semantic Scholar 的引用接口本次返回 HTTP 429，未取得完整被引清单。搜索引擎也未必收录当日新仓库，故另外直接核对了旧风车项目和循环图项目的固定提交。未穷尽学位论文、会议录、非英语文献、未公开材料及并行工作。

**结论**　本次可核验的增量是三叶以及任意固定更多叶风车的匹配下界、支撑该下界的有限计数方法和完整 Lean 证明。现有证据不足以确认数学结论、方法或形式化的全球优先权。
