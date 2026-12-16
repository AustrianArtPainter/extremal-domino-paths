# 各高度的阶梯可以共用一组阈值

固定 $d,b\ge0,\ \epsilon\in\{0,1\}$。宽 $2d$、高 $2j+\epsilon$。在第 $i$ 个列对（从零起）最下方竖配 $(j-A_i)_+$ 层双行，其余横配。记该标准阶梯的几何链总数为 $F_j(A)$，其中 $A_i$ 非负、沿列对不减。它没有内段，故也是真实路径总数。

**共同阈值定理。** 给定各高度的整数向量 $a_j=(a_{j,0},\ldots,a_{j,d-1})$，满足

$$
\begin{gathered}
 0\le a_{j,i}\le j,\qquad a_{j,i}\le a_{j,i+1},\\
 0\le a_{j+1,i}-a_{j,i}\le1.                                       \tag{GA1}
 \end{gathered}
$$

则存在一组固定的 $0\le A_0\le\cdots\le A_{d-1}\le b$，且 $A_i\le a_{b,i}$，使

$$
F_j(A)\ge F_j(a_j)\qquad(0\le j\le b).           \tag{GA2}
$$

允许 $A_i>j$，此时相应列对没有竖层。空宽或高度为零时只有空链。若 $j=0,\epsilon=1$，单行有 $d$ 张横牌，故 $F_0=d+1$，与参数无关。特别是 $b=0$ 的两种奇偶性都直接成立。下面只须考虑 $d,b>0$。

## 一　固定一层的连续列收益

以增加一层竖牌的收益为正。设 $t=0,\ldots,b-1$，第 $i$ 列对的参数从 $t+1$ 降至 $t$。若 $j\le t$，定义 $D_{i,t}(j)=0$。若 $j\ge t+1$，令

$$
k=j-t-1,\quad h=2t+\epsilon,\quad x_i=2i+1,\quad u_i=d-1-i,\quad
 W_i=\binom{2i+k}{k}\binom{u_i+h}{h}.
$$

按[标准阶梯增量](stairs.md)可得

$$
\begin{aligned}
 D_{i,t}(j)
 &=\binom{2i+1+k}{k}\binom{u_i+h}{h}
    -\binom{2i+k}{k}\binom{u_i+h+1}{h+1}\\
 &=W_i\left(\frac{k}{x_i}-\frac{u_i}{h+1}\right).                   \tag{GA3}
 \end{aligned}
$$

具体地，在从全横向下闭竖配区逐块添加的顺序中，这一块西南只有全竖前缀，东北只有全横后缀。不变的一正一负标记抵消，剩下上式。因而整张阶梯从全横起的净增量就是其所有 $A_i\le t<j$ 项的和，并不要求单独翻动任一块后仍是阶梯。

对任一非空连续列集 $I=[c,s]$，记 $D_{I,t}(j)=\sum_{i\in I}D_{i,t}(j)$。下文证明

$$
\begin{split}
 &D_{I,t}(j)>0,\quad t'\ge t,\quad j'-t'\ge j-t\\
 &\hspace{35mm}\Longrightarrow D_{I,t'}(j')>0.                    \tag{GA4}
 \end{split}
$$

特别地，固定 $t$ 时正号向较大 $j$ 保持。对 $j\ge t+1$ 按 $W_i$ 在 $I$ 归一为概率，记期望为 $\mathbb E$。由 (GA3)，只需证

$$
k\,\mathbb E(1/x_i)-\mathbb E(u_i)/(h+1)              \tag{GA5}
$$

分别对 $k,h$ 非减。这里把两参数当作独立非负整数。

## 二　增加 $k$

令 $a_i=\binom{u_i+h}{h}$ 在 $I$ 之外为零。它在非负整数上支撑连续且对数凹。$k$ 增一时 $W_i$ 乘 $(k+x_i)/(k+1)$，故 $\mathbb E(u_i)$ 不增。写 $m=\mathbb E x_i,\ v=\mathbb E(1/x_i)$，新的倒数均值为 $(1+kv)/(k+m)$。所以 $k\mathbb E(1/x_i)$ 不减恰等价于

$$
k(m-1)v\le k+1 .                          \tag{GA6}
$$

在 $k=0$ 或 $m=1$ 时立即成立。其他情形，在所有 $i\ge0$ 上取参考权

$$
\widetilde W_i=\rho^i\binom{2i+k}{k},\qquad 0<\rho<1 .
$$

选 $\rho$ 使其归一化后也满足 $\widetilde{\mathbb E}x_i=m$。确有此参数，因为均值连续，关于 $\log\rho$ 的导数为 $2\operatorname{Var}(i)>0$。当 $\rho\to0$ 时均值趋于一，当 $\rho\to1$ 时每个固定有限区间的质量趋于零，均值趋于无穷。

两概率之比是常数乘 $a_i/\rho^i$，仍对数凹。原概率减去参考概率，其非负处为一个区间，区间外为负。两分布同均值、同质量。因此对凸函数 $1/x$ 有

$$
v\le\widetilde{\mathbb E}(1/x_i).
$$

直接证明可从 $1/x$ 中减去穿过该区间两端对应点的弦，若只有一点则减去该点的切线。区间内余值非正，区间外非负，仿射函数的期望差为零。故只须对参考权证明 (GA6)。

保持 $\rho$ 不变，令

$$
Z_k=\sum_{i\ge0}\rho^i\binom{2i+1+k}{k},\qquad Z_{-1}=0 .
$$

由 Pascal 恒等式，$\sum_i\widetilde W_i=Z_k-Z_{k-1}$，且

$$
k\,\widetilde{\mathbb E}(1/x_i)
                   =Z_{k-1}/(Z_k-Z_{k-1}).
$$

这个比值随 $k$ 非减等价于 $Z_k^2\ge Z_{k-1}Z_{k+1}$。而

$$
\sum_{k\ge0} Z_k z^k=\frac1{(1-z)^2-\rho}
           =\frac{1}{1-\rho}\frac{1}{(1-\alpha z)(1-\beta z)},
 \quad\alpha=\frac1{1-\sqrt\rho},\quad\beta=\frac1{1+\sqrt\rho}.
$$

直接用 $Z_k=(\alpha^{k+1}-\beta^{k+1})/((1-\rho)(\alpha-\beta))$ 得两边之差为 $(\alpha\beta)^k/(1-\rho)^2>0$。故参考权满足 (GA6)，原权亦满足。选参考参数只为当前 $k$ 核验这条矩不等式，不需要让原分布在两步都与参考分布均值相同。

## 三　增加 $h$

此时乘子 $(u_i+h+1)/(h+1)$ 随 $u_i$ 增加，因而 $\mathbb E(1/x_i)$ 不减。令 $a'_u=\binom{2(d-1-u)+k}{k}$ 在 $u$ 对应 $I$ 时取此值，其他位置取零。它也支撑连续且对数凹。换指标得

$$
\frac{\mathbb E u}{h+1+\mathbb E u}
   =\frac{\sum_{v\ge0}a'_{v+1}\binom{v+h+1}{h+1}}
          {\sum_{v\ge0}a'_v\binom{v+h+1}{h+1}} .                   \tag{GA7}
$$

令 $h$ 增一，分子分母各项同乘随 $v$ 增加的 $(v+h+2)/(h+2)$。比值不增，因为 $v<w$ 时 $a'_{v+1}a'_w\ge a'_v a'_{w+1}$，清分母后两两合并即可，含左端可能为零的分母项。于是 $\mathbb E u/(h+1)$ 不增。两方向合计即证 (GA4)。

## 四　每层取最左可行切点，并证明切点相容

固定 $t$。把参数大于 $t$ 称为本层取横，其他列对本层取竖，仅在 $j>t$ 有实际区别。记

$$
L_{j,t}=\min\{i:a_{j,i}>t\},\qquad
 H_{i,t}=\min\{j:a_{j,i}>t\},
$$

前一空集取 $d$，后一空集取 $+\infty$。取横的列是以 $L_{j,t}$ 为首的后缀。$H_{i,t}$ 沿 $i$ 不增。由 (GA1)，

$$
H_{i,t+1}\ge H_{i,t}+1 .                      \tag{GA8}
$$

选最小整数 $c_t\in[L_{b,t},d]$，使

$$
D_{[c_t,s],t}(H_{s,t}-1)\le0
                                \qquad(c_t\le s<d).                \tag{GA9}
$$

所有需要检验的 $H$ 都有限且至少为一。$d$ 总是候选。用固定切点 $c_t$ 表示在所有高度都让编号 $\ge c_t$ 的列对在本层取横。

**逐高度核验。** 写 $L=L_{j,t}, c=c_t$。若 $c<L$，原来取竖的 $[c,L-1]$ 现在取横，其收益变化为 $-D_{[c,L-1],t}(j)$。由于 $j\le H_{L-1,t}-1$，(GA9) 和 (GA4) 保证此变化非负。若 $L=c$，无需改变。

若 $L<c$，要证 $D_{[L,c-1],t}(j)\ge0$。反设不然，取最大的 $v\in[L,c-1]$ 使 $D_{[v,c-1],t}(j)<0$。因 $v\ge L_{b,t}$，由 $c$ 最小，存在 $s\ge v$ 使

$$
D_{[v,s],t}(j')>0,\qquad j'=H_{s,t}-1<j .
$$

若 $s<c$，由 (GA4) 该段在 $j$ 也为正。扣掉这段后 $[s+1,c-1]$ 必负，既不能空也违背 $v$ 最大。若 $s\ge c$，则 $[v,c-1]$ 在 $j'$ 非正，否则在 $j$ 仍正。同时 $[c,s]$ 在 $j'$ 由 (GA9) 非正，两段相加又矛盾。逐高度核验完成。

**跨层核验。** 若 $c_{t+1}<c_t$，置 $v=c_{t+1}$。则 $v\ge L_{b,t+1}\ge L_{b,t}$。由 $c_t$ 最小，某个 $s\ge v$ 满足 $D_{[v,s],t}(H_{s,t}-1)>0$。这里 $H_{s,t+1}$ 也有限，由 (GA8)、(GA4) 得 $D_{[v,s],t+1}(H_{s,t+1}-1)>0$，违反第 $t+1$ 层的 (GA9)。所以 $c_t$ 沿 $t$ 不减。将 $L_{b,t}$ 放进候选的下界正是为了避免在从未取横的位置错误截断首次取横时刻。

最后令

$$
A_i=\#\{0\le t<b:c_t\le i\}.
$$

这些 $A_i$ 随 $i$ 非减。切点的跨层顺序保证对每个 $i$ 恰好在 $0\le t<A_i$ 取横。并且 $c_t\ge L_{b,t}$，故若 $t<A_i$ 则 $t<a_{b,i}$，即 $A_i\le a_{b,i}$。于是最终确为同一组标准阶梯。把每层的非负变化相加就是 (GA2)。只用固定一层的连续列和，不需要假设任意两个阶梯的总差也单次交叉。
