# Entries 685 and 690 · Two 11-vertex counterexamples

These examples reproduce the work cited below. [Eleven.py](Eleven.py) decodes both graph6 strings, checks connectivity, and tests all $2^{11}$ vertex subsets for 2-domination. A subset qualifies exactly when each unselected vertex has at least two selected neighbors.

## 685 · WOW 389a with the floor convention

The witness `J??FFfwt{__` from [Gausz, PR 10203](https://github.com/google-deepmind/formal-conjectures/pull/10203) has 23 edges and sorted degrees $1,1,3,3,4,4,5,5,6,6,8$. The largest multiplicity is two. The second degree, corresponding to the floor of $11/4$, is one, and two vertices have degree at most two. The proposed bound is $2(1+2)-1=5$. The computed minimum is six, attained for example on vertices 0 through 5. This says nothing about either of the other quartile conventions in the catalogue.

## 690 · WOW 399c

Use the graph `JoZfnjtrwC?` from [Lucas Daniel Flowers and collaborators, PR 10437](https://github.com/google-deepmind/formal-conjectures/pull/10437). Its sorted degree sequence is $1,3,3,6,7,7,7,7,7,7,7$. The largest index $k$ with $k+d_k$ at most eleven is four. Enumerating all subsets within each neighborhood gives the local independence numbers in vertex order

    2 3 3 2 2 2 4 3 3 3 1

The minimum has multiplicity one, so the proposed bound is $2(4)/3+2=14/3$. The minimum size of a 2-dominating set is five, attained on vertices 0, 1, 2, 3 and 10. Thus $15>14$ after multiplying by three. Only integer comparisons are needed.

Run `python3 Eleven.py` with assertions enabled to reproduce both finite checks.

[Eleven.lean](Eleven.lean) encodes the two adjacency lists explicitly. Four theorems check the lower bounds and exhibit matching upper bounds by kernel reduction with no axioms. The graph6 decoding, degree statistics and remaining graph properties are checked separately in Python.
