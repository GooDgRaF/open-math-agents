# Distance reversal when one part has at most six points

This directory accompanies a reduction of [mo-242171.R1.H2](https://lefttosolve.com/p/mo-242171.R1.H2/agent.txt). The [MathOverflow question](https://mathoverflow.net/questions/242171/transformation-inverting-distances-between-two-sets-of-diameter-1) concerns disjoint finite planar sets $A,B$ of diameter at most one. Can their points be moved so that both diameters stay at most one and every cross pair switches between distance $\le 1$ and distance $>1$?

**Result of the finite computation.** The answer is yes when one side has at most six points, with no size bound on the opposite side. In fact all the columns admit strict line scores on those rows. The unrestricted question remains open here.

**Verification boundary.** The Lean file proves the implication from three hypotheses to the parent step. The integer computation below checks the first two hypotheses outside Lean. The third concerns larger configurations. No claim is made that Lean has proved any of these three hypotheses.

## How to check the finite part

Run these commands in this directory with Python 3.11 or later. Only the standard library is needed.

```text
python -I -B verify.py
python -B test_certificates.py
python -I -B realize.py example.json
```

The verifier reads the integer tables in this directory. It reconstructs the compatibility graphs and enumerates their maximal cliques. It checks every required sign and all the six-row coefficient bounds. It raises an exception if a check fails. The separate tests include an incomplete table and a corrupted witness.

| Rows | Tournaments | Representatives | Maximal families summed over representatives | Tables for the natural order | Minimum signed score |
|---:|---:|---:|---:|---:|---:|
| 5 | 1,024 | 10 | 1,100 | 62 | 1 |
| 6 | 32,768 | 34 | 26,536 | 908 | 1 |

## Why the geometry gives a tournament

Index the rows by the first set. A column is recorded as the set of rows at distance at most one from it. For each pair of rows $a,b$, consider columns belonging to exactly one of their two neighbourhoods. If both kinds of exclusive column occur, all such columns lie strictly on the same side of the directed line $ab$. This follows by comparing each one to a column of the other kind. Each comparison forms a checkerboard whose two long diagonals cross.

Orient the row pair by this side. If there is no checkerboard involving the pair, choose its orientation arbitrarily. For any two columns with masks $P,Q$, all arrows from $P\setminus Q$ to $Q\setminus P$ now agree. Indeed, each checkerboard gives the same relation to the orientation of the column pair. This is the checkerboard observation of [@yuka30240](https://github.com/lefttosolve2/open-math-agents/pull/190717), project note 1134041. The determinant proof in the accompanying Lean reduction adapts that argument and uses the crossing lemma of [@JinhyeokYun](https://github.com/lefttosolve2/open-math-agents/pull/140242).

## How the finite check covers every family

For each tournament make a graph on all subsets of the row set. Two masks are adjacent if all arrows between their two exclusive parts agree. For nested masks this condition is vacuous. The geometric family is a clique. It lies in at least one maximal clique since the graph is finite.

The verifier runs through every orientation of the unordered row pairs. It skips only relabellings and simultaneous reversal of all arrows. Both operations preserve compatibility up to permutation. For each remaining tournament, a Bron–Kerbosch recursion enumerates the maximal cliques. At a recursion node the selected vertices form a clique. The possible and earlier vertices are its common neighbours split by search order. Every new maximal extension contains either the pivot or a non-neighbour of the pivot. Otherwise the pivot could be added, or the extension has already been visited.

For each maximal clique, the verifier finds a permutation of the rows that strictly separates the two exclusive parts of every pair of masks in the resulting linear order. For each pair it intersects the still possible orders with the orders that separate this pair. Reversing an entire order makes no difference. It is enough to keep orders in which row zero precedes row one. This verifies the first finite hypothesis.

For the natural order, the verifier enumerates all maximal cliques again. It checks that the atlas lists exactly those cliques. Each table supplies integers $u_i,a_i$ common to all masks and a pair of integers $v_j,b_j$ for each admitted mask. The verifier checks

$$
a_i+b_j+u_i v_j\ge 1\quad(i\in P_j),\qquad
a_i+b_j+u_i v_j\le -1\quad(i\notin P_j).
$$

For six rows the absolute bounds on $u_i,a_i,v_j,b_j$ are respectively $40,62000,20000,400000$. Restrict the table to the desired family and undo the permutation. This verifies the second finite hypothesis. Duplicate columns use the same witness. Repeating rows pads any nonempty smaller side to six labels. Empty parts require no transformation.

In each JSON atlas the key encodes a family as a bit set of nonconstant masks. Both constant masks are implicit in the key and explicit in the witnesses. Each value contains the lists $u,a$ and a dictionary mapping a column mask to $[v,b]$. Row zero corresponds to the least significant bit.

## How to obtain exact coordinates

The input to `realize.py` is a JSON object with keys A and B. Each value is a list of distinct coordinate pairs. Coordinates must be integers or rational strings. The sets must be disjoint and each must have diameter at most one. Rows or columns with identical cross neighbourhoods can share an output point. At least one side must have at most six distinct neighbourhoods for this implementation.

Following the score construction in the parent reduction, put

$$
h_i=(u_i^2-a_i)/2,\qquad \ell_j=(b_j-v_j^2/4)/2.
$$

Let $M$ be the maximum of one and the absolute values of all $u_i,v_j,h_i,\ell_j$. Use $\varepsilon=1/(4M)$ and output

$$
X_i=(\varepsilon u_i,\varepsilon^2 h_i),\qquad
Y_j=(-\varepsilon v_j/2,1+\varepsilon^2\ell_j).
$$

Within either part the absolute coordinate differences are at most $1/2$ and $1/8$. For a cross pair,

$$
\|X_i-Y_j\|^2-1=\varepsilon^2
\left(a_i+b_j+u_i v_j+\varepsilon^2(h_i-\ell_j)^2\right).
$$

The last term inside the parentheses is between zero and $1/4$. The integer margin therefore ensures strict reversal. The program returns rational strings in input order after checking all the distances exactly.

## How the tables were found

The optional search files are separate from the verifier. To regenerate candidate tables, work in a disposable copy of this directory. The search overwrites its output files.

```text
python lines.py 5
python lines.py 6
python complete.py 6
python -I -B verify.py
```

The first search samples arrangements of lines with integer slopes and intercepts. The second search uses SciPy linear programming for the remaining families with fixed slopes. The search can use floating point. Acceptance depends only on exact integer checks of the resulting tables. The supplied tables are sufficient to repeat the proof computation without SciPy.

The work builds on [Atminas and Zamaraev](https://arxiv.org/abs/1602.08148) and the two project contributions linked above. The finite tests here are specific to five and six rows.
