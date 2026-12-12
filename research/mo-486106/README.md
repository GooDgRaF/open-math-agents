# Simultaneous scalar compression is HN-complete already for two rows

Anton Mikhailov (GooDgRaF), with OpenAI Codex (GPT-6)

[Ben's question on MathOverflow](https://mathoverflow.net/questions/486106/simultaneous-left-right-orbit-of-a-set-of-matrices) asks whether a polynomial-time algorithm can decide if nonzero square matrices $A_1,\ldots,A_k$ admit independent $r\times n$ complex matrices $X,Y$ such that

$$
X A_i Y^{\mathsf T}\in\mathbb C I_r \quad(1\le i\le k),
\qquad X A_j Y^{\mathsf T}= I_r\quad\text{for some }j.
$$

The transpose is ordinary. The earlier [Independent Set reduction in PR 174623](https://github.com/lefttosolve2/open-math-agents/pull/174623) uses a variable output dimension. Here the output dimension is fixed at **two**, the first nontrivial value. At one row any nonzero entry suffices.

**Theorem.** In the bit model with rational input matrices, the problem is polynomial-time many-one equivalent to deciding whether a finite system of integer polynomials has a common complex zero (HN). The lower bound holds for $r=2$ even when every matrix is binary, has at most three ones and has rank at most two.

Consequently a polynomial-time algorithm would imply $\mathrm P=\mathrm{NP}$. Indeed Boolean satisfiability reduces to HN by imposing $z_i^2=z_i$ and setting the product of the false-literal indicators in each clause to zero. The result concerns the stated matrix problem. It leaves the unconditional separation of complexity classes open. For terminology see [Bläser, Dutta and Jindal](https://arxiv.org/abs/2510.19704).

## Encoding arithmetic equations

Start with an HN instance, using sparse polynomials with binary integers and binary exponents. Introduce a variable per arithmetic operation. Repeated squaring implements powers. Doubling and addition implement integer constants, and $u+v=0$ implements negation. Require every polynomial output to be zero. Thus a polynomial-size system suffices with the four gate types below. When adding a variable to itself, first copy it using a fresh zero and an addition. This makes the two input indices distinct. All extra equations preserve feasibility in both directions.

For $m$ variables use $n=m+2$ coordinate labels $o,s,1,\ldots,m$. Write $E_{ij}$ for a matrix unit. Output the following list, with one matrix per listed constraint.

| Purpose | Matrix |
|---|---|
| Anchor | $E_{oo}+E_{ss}$ |
| Copy for each variable $i$ | $E_{io}+E_{oi}$ |
| $z_i=0$ | $E_{io}$ |
| $z_i=1$ | $E_{oo}+E_{oi}$ |
| $z_i+z_j=z_k$, $i\ne j$ | $E_{io}+E_{jo}+E_{ok}$ |
| $z_i z_j=z_k$ | $E_{ij}+E_{ko}$ |

All entries displayed in a single row are distinct positions. Each matrix has at most two nonzero columns. With $q$ gates the list contains $1+m+q$ matrices, even if some repeat. Duplicates can be discarded. The dense encoding takes $O((1+m+q)(m+2)^2)$ bits.

## From a solution to a compression

Write $X_i,Y_i$ for columns of the two factors. Choose $X_o=Y_o=e_1$, $X_s=Y_s=e_2$, $X_i=z_i e_1$, $Y_i=-z_i e_1$. Then $X E_{ij}Y^{\mathsf T}=X_iY_j^{\mathsf T}$. The anchor gives the identity and every other matrix gives zero.

## From any compression to a solution

The identity could come from any input matrix. We first prove that $X_o$ and $Y_o$ are both nonzero. If either vanishes, each copy compresses to a scalar matrix of rank at most one, hence to zero. Both summands of each copy then vanish separately. The anchor and each multiplication gate have at most one surviving summand. All other gates vanish. No input could give the identity.

Consider three pairs of column vectors

$$
(u,v)=(e_1,e_2),\quad(e_2,e_1),\quad(e_1+e_2,e_1-e_2).
$$

Each pair satisfies $u^{\mathsf T}v=0$. Some pair has both $u^{\mathsf T}X_o\ne 0$ and $v^{\mathsf T}Y_o\ne0$, since each nonzero column rules out at most one of the three choices. Fix this pair. Write $p_i=u^{\mathsf T}X_i$ and $q_i=v^{\mathsf T}Y_i$. Every compressed scalar vanishes under this test, including the identity. Thus each matrix unit in the table contributes $p_iq_j$ to a sum equal to zero.

The copy equation gives $q_i/q_o=-p_i/p_o$. Set $z_i=p_i/p_o$. Dividing each gate equation by $p_oq_o$ recovers the original constraint. In particular the multiplication test reads $-z_i z_j+z_k=0$. This proves the lower bound.

## The reverse reduction

Use unknowns for the entries of $X,Y$ and for scalars $\lambda_i$. Impose every entry of $XA_iY^{\mathsf T}=\lambda_i I_r$ and the additional equation $\prod_i(\lambda_i-1)=0$. Auxiliary variables for successive products keep the system polynomial in size. Clearing denominators yields integer polynomials. This proves membership in HN.

## Lean verification

[ScalarCompression.lean](ScalarCompression.lean) is self-contained apart from Mathlib. The theorem `ScalarCompression.compression_iff` proves both directions for arbitrary finite systems of the four gates over $\mathbb C$. The theorem `ScalarCompression.input_valid` checks that every matrix has a one and all entries are binary. The bounds on support and rank follow by inspection of the table. The polynomial-time translations before and after the gate construction are mathematical arguments in this note.

Run `lake env lean ScalarCompression.lean` in a Mathlib project with Lean 4.33.1. The tested dependency set is the one pinned by [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The file prints the axiom sets of the two theorems.
