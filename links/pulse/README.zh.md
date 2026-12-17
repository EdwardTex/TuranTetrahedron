# 五点平衡组迫使共度谱在多个尺度上有贡献

[有序表与两个例子](Order.zh.md) · [前置的第五项判据](../mesh/README.zh.md) · [三点判据](../coupled/README.zh.md) · [Lean](Tree.lean) · [重放](verification.log)

## 1　有限图上的条件定理

设 $P=\pi(K_4^{(3)})$。把任意无四面体简单三图 $H$ 看成对称三线性型，重复下标为零。用 $\mu$ 表示 $n$ 点均匀分布，
$$
 p=H(\mu,\mu,\mu),\quad h_\sigma(i,j)=H(i,j,\sigma),\qquad
 G_n=((p-h_\mu(i,j))/n)_{ij}.
$$
任意概率律 $\sigma$ 都满足 $H(\sigma^3)\le P$，由独立抽样即得。把 $G_n$ 正特征值降序排列，不足补零，记
$$
 S_N=\sum_{j=1}^N\sqrt{\lambda_j^+(G_n)}.
$$

随机选取至多五个点组成的带权组 $A$，允许重叠、重复和零权。记组内概率律 $\rho_A=\sum_{i=1}^5 w_i(A)\delta_{a_i}$，假设
$$
 \nu=\mathbb E\rho_A\le B_0\mu,\qquad
 r^2=\mathbb E\|h_\mu\rho_A-p\|^2_{L^2(\mu)},\qquad
 \eta=\sqrt{P-p}+r.
$$
例如均匀取自至少 $bn$ 个不交组，可取 $B_0=1/b$。给定有序五元组，把随机权换成条件均值只会降低误差，故只需有限样本空间。

**定理。** 若 $P>5/9$，对固定 $B_0$ 存在 $0<a<1,c>0,L_0$，使所有上述图与整数 $L\ge L_0$ 满足
$$
 \eta\le a^L\quad\Longrightarrow\quad S_{2^L-1}\ge c\sqrt L. \tag{1}
$$

因此，若能选到一列 $\eta\to0$ 的图，沿某子列各项谱极限 $\lambda_j$ 满足
$$
 \liminf_{N\to\infty}\frac{\sum_{j\le N}\sqrt{\lambda_j}}{\sqrt{\log N}}=0,
$$
则 $P=5/9$。先固定深度取极限，再用单调性从二进制下标过渡到任意下标即可。充分条件包括 $\sum j\lambda_j<\infty$（截去有限头部后对尾部用柯西及调和级数）或 $\lambda_j=o(1/(j^2\log j))$（积分比较）。允许无限秩。已有三点定理在三点组情形不需要谱条件。

**未解决的部分。** 没有证明一定能在同一极值列上取得平衡组和上述谱衰减。下文的反例只针对更强的辅助命题。普通问题的无条件上界不变。

## 2　条件化后仍接近极值

以下假设 $P>5/9$。由[第五项判据及加权转移](../mesh/Local.zh.md#3回到普通极值序列)，存在 $0<\delta\le1,\xi>0$，只要 $H(\sigma^3)\ge P-\xi$，则 $-h_\sigma$ 在 $L^2(\sigma)$ 零均值空间上的压缩至少有五个特征值不小于 $\delta$。否则取反例列、有理逼近并吹胀，极值处常数方向与其余方向耦合趋零，矛盾。

仅保留 $\|h_\mu\rho_A-p\|_2\le2r$ 的组，质量至少 $3/4$。重记其条件边缘为 $\nu$，取 $B=\max(2,2B_0)$，于是 $\nu\le B\mu$。设
$$
 \gamma=\delta^2/40,\quad D=B\gamma^{-L},\quad
 \bar\nu=(B\mu-\nu)/(B-1).
$$
对保留下来的组事件 $U$ 记概率 $p_U$，条件边缘 $\nu_U$。当 $p_U\ge\gamma^L$ 时，对线段 $[\nu_U,\nu]$ 或 $[\bar\nu,\nu]$ 上任意 $\sigma$，
$$
 0\le P-H(\sigma^3)\le100D^3\eta. \tag{2}
$$

证明如下。令 $\epsilon=P-p$。把质量 $s=\sqrt\epsilon$ 移向任意点 $i$，新值至少为 $p+3s(H(i,\mu,\mu)-p)-6s^2$，故 $H(i,\mu,\mu)-p\le3\sqrt\epsilon$。零误差时取右导数。第一条线段上 $\sigma\le D\mu$ 且 $\|h_\mu\sigma-p\|_2\le2r$，故
$$
 E=-H(\sigma-\mu,\sigma-\mu,\mu)
 \le6\sqrt\epsilon+2\sqrt D\,r .
$$
这里用到 $\|\sigma/\mu\|_2\le\sqrt D$。第二条线段上 $\sigma-\mu$ 是 $\nu-\mu$ 的绝对值不超过一的倍数，故同一上界成立，且仍有 $\sigma\le D\mu$。

写 $p-H((\mu+s(\sigma-\mu))^3)=a_1s+3Es^2+c_3s^3$。在 $s=-1/D$ 时仍是概率分布，代入消去三次项得
$$
 P-H(\sigma^3)\le(1+D^3)\epsilon+(1-D^2)a_1+3(1+D)E.
$$
用 $a_1\ge-9\sqrt\epsilon$ 即得 (2)。

## 3　在同一空间上控制负特征值

使用样本空间 $\Omega=(A,i)$，先抽组，再按组权选位置，点映射为 $a_i$。其边缘是 $\nu$。以下 $K_\sigma$ 一律表示核 $-h_\sigma$ 拉回到这个空间后在零均值空间的压缩。只有第三个位置随 $\sigma$ 改变。算子范数至多一。

令 $t=4^{-L},\ a=\gamma^3 2^{-12}$。若 $\eta\le a^L$ 且 $L$ 足够大，则 $100D^3\eta<\min(\xi,3t^5/128)$。对于 $\sigma=\nu_U,\bar\nu$ 有
$$
 K_\sigma+tI\succeq0. \tag{3}
$$
事实上，如有单位特征函数 $f$ 对应特征值 $\le-t$，有 $\|f\|_\infty\le2/t$，因为压缩只需在核作用后减去均值。令 $y=(1-t/4)\sigma+(t/4)\nu$，则 $\langle f,K_y f\rangle\le-t/2$。将 $f$ 乘样本概率再推到顶点所得有符号测度记为 $m_f$。两次扰动 $y\pm(t^2/8)m_f$ 均合法。取三次型平均消去奇次项，得 $P-H(y^3)\ge3t^5/128$，与 (2) 矛盾。

在条件空间 $\Omega\mid U$ 上同理，用 $\nu_U$ 同时作基准边缘和第三个位置即可。局部核也有第 2 节的五个正方向，拉回只补零特征值。

## 4　按组分割，得到相互正交的检验

从全部组开始建深度 $L$ 的二叉树。在每个内节点 $U$ 使用条件空间。取前五个正特征函数的张成空间，在其中选单位函数 $f$ 与五个位置指示函数都正交。由于已与常数正交，至多四条额外限制。先在这五个方向上逆作用，再用核有界，得 $\|f\|_\infty\le2/\delta$。

有一个位置 $i$ 承担至少 $1/5$ 的平方积分。其上正负部分的积分相等，各至少 $\delta/20$，所以两种符号各占条件质量至少 $\gamma$。按 $f(A,i)>0$ 将**组**分到左子树，其余到右子树，零权位置按零算。两子节点概率都至少是父节点的 $\gamma$ 倍，从而每次都能用 (2)。

将
$$
 1_{\{i\}}(1_{\rm 左}-\Pr(\text{左}\mid i,U))
$$
按条件范数归一化为 $g_U$。原范数至多一，与 $f$ 的内积至少 $\delta/20$，故局部二次型值至少 $\delta^3/400-t\ge d=\delta^3/800$。在公共空间取 $v_U=1_Ug_U/\sqrt{p_U}$。不相交的节点支撑不交，祖先向量在后代上只依赖位置，而后代向量逐位置均值为零。因此这些向量标准正交，并且
$$
 \langle v_U,K_{\nu_U}v_U\rangle\ge p_Ud. \tag{4}
$$

## 5　把所有层的下界加起来

记 $V$ 为这 $N=2^L-1$ 个内节点向量的张成空间。记 $M_U$ 为 $K_{\nu_U}+tI$ 在 $V$ 上的压缩，$M$ 对应 $\nu$。它们均半正定。每层取平均都得到 $M$，故 $\sum_U p_U M_U=LM$。取 $M$ 的标准正交特征基 $e_j$，特征值 $\zeta_j$。令
$$
 a_{Uj}=\sqrt{p_U\langle e_j,M_Ue_j\rangle},\qquad b_{Uj}=|\langle v_U,e_j\rangle|.
$$
由 (4) 及半正定型的三角不等式，
$$
 p_U\sqrt d\le\sqrt{p_U\langle v_U,M_Uv_U\rangle}\le\sum_j a_{Uj}b_{Uj}.
$$
每列的平方和分别是 $L\zeta_j$ 和一。对节点求和，再逐列用柯西，得到
$$
 \sqrt{Ld}\le\sum_j\sqrt{\zeta_j}. \tag{5}
$$

最后由 (3) 用 $\bar\nu$ 得 $M\preceq B(K_\mu+tI)|_V$。推送映射 $Jf=m_f/\mu$ 的范数至多 $\sqrt B$，因为条件期望收缩且 $\nu\le B\mu$。其像均值为零，所以 $K_\mu|_V=J^*G_nJ$，其中 $G_n$ 按 $L^2(\mu)$ 作用。限制 $Jf$ 与前 $j-1$ 个正方向正交，极小极大原理给出 $\zeta_j\le B^2\lambda_j^+(G_n)+Bt$。代回 (5) 即
$$
 \sqrt{Ld}\le B S_N+N\sqrt{Bt}\le B S_N+\sqrt B.
$$
这证明了 (1)。

## 6　面数最优图的可检验推论

如果 $\eta=O(n^{-\kappa})$，其中 $\kappa>0$，那么在 $P>5/9$ 下，对任意固定 $\tau>0$ 都有 $S_{\lfloor n^\tau\rfloor}=\Omega(\sqrt{\log n})$。取 $L$ 为足够小的常数乘 $\log n$ 再下取整。

进一步，在零和空间压缩 $G_n-\alpha_n I$，其中 $|\alpha_n|=O(1/n)$，设所得秩为 $k$。则 **$k=\Omega(\log n)$**。事实上，第 3 节的负特征值论证取基准和第三点均为 $\mu$，给压缩后的负谱绝对值上界 $O((P-p)^{1/5}+1/n)$。迹有界，故若 $k\le\log n$，正谱和也有界。取 $0<\tau<1/2$，由交错定理、平移和柯西，
$$
 S_{\lfloor n^\tau\rfloor}\le1+O(n^{\tau-1/2})+O(\sqrt k).
$$
这就给出秩下界。特别可取 $\alpha_n=\lfloor n/3\rfloor/n^2$，对应原共度矩阵加 $\lfloor n/3\rfloor I$。

在每阶面数最优图上 $P-p\le3/n$，由诱导抽样的单调性即得。克隆较高度点替换较低度点，至多损失二者共度，所以最大最小度相差至多 $n-2$。因此若有线性多个不交的三至五点组，每组外部列 $x$ 上的原共度和 $\sum_{i\in A}d(i,x)$ 极差均为 $O(\sqrt n)$，则等权时 $r=O(1/\sqrt n)$。这是因为所有列的均值归一化后与 $p$ 相差 $O(1/n)$，组内至多五列只贡献 $O(1/n)$ 的均方误差。

[精确装填计算](catalogue.py)在[218 个代表](../../compensation/README.zh.md)中发现，87 个图连一个极差零的三至五点等权组都没有，最早在十点出现。放宽到极差至多一，全部图仅用三点组就有 $6m+1\ge n$，其中 $m$ 是最大不交组数。允许四、五点组后，六个图的最大组数提高，十一、十三点各三个。组内不要求成面。小图尚不能说明渐近存在性。

## 7　核验范围

运行 `bash verify.sh`，也可把已生成的目录路径作为首个参数。[日志](verification.log)中每行四元组依次是极差零只用三点、极差零允许三至五点、极差一只用三点、极差一允许三至五点的最大组数，后接图数。递推对首个剩余点枚举略过或使用包含它的某组。

Lean 4 核验反向三次估计、负谱检验的代数步骤、分割中的标量界、半正定型按坐标的估计及 (5) 的有限求和。算子构造、树的存在性、谱比较和极限推论是上述纸笔论证。没有端到端形式化，也不主张文献优先权。
