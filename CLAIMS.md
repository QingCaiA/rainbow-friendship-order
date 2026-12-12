# 定理到 Lean 证明的对应表

[中文概述](README.zh-CN.md) · [证明](PROOF.md) · [查新与边界](PRIORITY.md) · [验收输出](verification/check.txt)

## 主声明

| 结论与量词 | Lean 声明 | 地位 |
|---|---|---|
| 三叶风车，存在正整数 $L$，对充分大 $k$ 有 $f(k)/L<g(F_3,k)\le801f(k)$ | [Rainbow.Graph.three_blades](Rainbow/Order.lean#L68) | 本次一般定理的直接特例 |
| 任意固定 $t\ge1$，先选正整数 $L_t$，再对充分大 $k$ 找最小阈值及两侧界 | [Rainbow.Graph.friendship_order](Rainbow/Order.lean#L48) | $t\ge3$ 的匹配下界为本次增量 |
| 对每个充分大的 $k$，在 $\lfloor f(k)/L_t\rfloor$ 阶存在一个确实可实现的配额，所有实现都含彩虹风车 | [Rainbow.Graph.wind_forcing](Rainbow/Order.lean#L24) | 下界的具体量词。允许任意固定自然数 $t$，阈值定理单独要求 $t\ge1$ |
| 无彩虹风车的染色中，小色有序边数至多 $R_q b^2+T_q A(1+\ln n)$ | [Rainbow.Layer.windmill_mass](Rainbow/MassBound.lean#L117) | 本次有限估计。要求 $1\le b\le A\le b^2$、$n^2\le b^3$，每个小色至多 $b$ 条无向边，每色至多 $A$ 条。不需要 $An\le b^3$ |
| 所有正叶片数均属原题退化度二的分支 | [Rainbow.Graph.wind_degeneracy](Rainbow/Order.lean#L73) | 范围核对 |
| 从 $\lceil800 f(k)\rceil$ 起，所有配额都有避开彩虹风车的实现 | [Rainbow.Graph.wind_upper](Rainbow/Order.lean#L14) | 沿用既有上界 |

这里 $f(k)=\sqrt{k^3/\ln k}$ 是 [Rainbow.scale](Rainbow/Budget.lean#L17)。`IsLeast` 给出阈值本身的最小性。上下界确定增长阶，没有给出阈值的精确整数公式、最优常数或随 $k$ 增长的叶片数的匹配阶。

## 对象与计数

- [Wind、对称性及无环性](Rainbow/FanGraph.lean#L18) 以 `none` 为中心，`some (i,false)` 和 `some (i,true)` 为第 $i$ 片的外端点。边由中心与外端点、同一片的两个不同外端点组成。
- [Copy 与 Universal](Rainbow/Graph.lean#L17) 同时规定顶点单射、边色相同只允许同一无向边、配额精确实现以及所有更大图阶的量词。[wind_iff](Rainbow/FanGraph.lean#L181) 双向证明无向图定义和[带标记叶片](Rainbow/Windmill.lean#L19)一致。
- [mass、nbr、Caps](Rainbow/Basic.lean) 忽略对角线，对称映射只在不同点之间计数。`mass` 把无向边计两次。[Matches](Rainbow/Simultaneous.lean) 因而使用 `2*w i`，不对每点的局部度作规定。

## 证明链

下表中新计数定理位于 `Rainbow.Layer`。每一行均可沿源码导入追至定义。

| 证明步骤 | 可检查位置 | 作用 |
|---|---|---|
| 1 | [fan_transversals](Rainbow/Windmill.lean#L150)、[fan_lists](Rainbow/SmallRow.lean#L26)、[listed_row](Rainbow/SmallRow.lean#L124) | 沿用极大不交族和小色度估计 |
| 2 | [augment](Rainbow/Medium.lean#L56)、[slice_card](Rainbow/Medium.lean#L81) | 每点补至多一个颜色，使当前尺度内大于 $A/L$ 的未列色邻点总数可控 |
| 3 | [height 与 low_card](Rainbow/Rank.lean#L46)、[bands](Rainbow/Bands.lean#L28) | 按叶端未列出星色的最大星大小分层，限制层内顶点数和总层数 |
| 4 | [double_bound](Rainbow/Double.lean#L40)、[screen](Rainbow/Screen.lean#L81)、[prune](Rainbow/Prune.lean#L101) | 复用双标记小边上界，筛选保留目标，给出逐行被舍弃的代价 |
| 5 | [Links.cap](Rainbow/Loads.lean#L64)、[Links.band_row](Rainbow/Row.lean#L102) | 控制同一目标被反复计入的次数，得到证明式 (1) |
| 6 | [bad_total](Rainbow/Energy.lean#L42)、[spill_bound](Rainbow/Energy.lean#L97)、[energy](Rainbow/Energy.lean#L117) | 把有向行估计变成有序对的加权平方估计 |
| 7 | [cross_square](Rainbow/Cross.lean#L32)、[local_square](Rainbow/Local.lean#L55) | 证明式 (2)、(3)。全图仅一次支付小色邻点代价，局部平方估计将小色边计入例外 |
| 8 | [observer_bound](Rainbow/Observer.lean#L132)、[finish](Rainbow/Finish.lean#L19) | 证明式 (4)，用观察点的实际重数加权，消去跨层项 |
| 9 | [reduced](Rainbow/MassBound.lean#L23)、[lists_mass](Rainbow/MassBound.lean#L102) | 合并两种平方估计与筛选代价，常数见同文件 |
| 10 | [StrongBudget](Rainbow/Budget.lean#L27)、[host_square](Rainbow/Budget.lean#L228)、[eventual_strong](Rainbow/Budget.lean#L316) | 验证取整后的阈值尺度满足有限估计，检查余数及两类配额 |
| 11 | [any_budget](Rainbow/AnyBudget.lean#L64)、[upper](Rainbow/Upper.lean#L65)、[realize](Rainbow/Realize.lean#L179) | 复用无附加限制的存在性和避开所有彩虹圈的上界构造，最终合成见 [Order](Rainbow/Order.lean) |

## 核验方式

[Audit.lean](Audit.lean) 打印定义，逐一检查所有显式命名的公开定理与引理并输出各自的传递公理。末段还打印三叶、一般阈值、强迫向量、有限估计的完整证明项。库级审计包括私有声明及生成项。[Replay.lean](Replay.lean) 先确认基础环境不含本项目，随后将全部项目声明提交给 Lean 内核。若多个模块独立生成同名等式定理，只有参数、类型、证明项和同组名称完全相同时才允许按同一声明计数。

[verify.py](verify.py) 在临时空目录中从源文件串行编译，记录版本、依赖提交、审计和内核重放。它不把数学库及 Lean 自身从零构建，复用锁定版本的外部依赖构建产物。该脚本的源码扫描是附加检查，数学结论的核验依据是 Lean 内核。
