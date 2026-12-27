module

public import LeanLab.RieselVaughan1983.Section9Lemma6

/-!
# Proof of the Riesel and Vaughan 1983, the theorem on eighteen primes entry

`LeanLab/RieselVaughan1983/Section9Lemma6.lean` proves `theorem_LS3` and `corollary19_LS3`, the
theorem of H. Riesel and R. C. Vaughan, *On sums of primes*, Ark. Mat. 21, 1983, and the remark
after it, from the hypotheses named in the Challenge.

Route, as in the paper. Mann's theorem reduces the claim to a lower bound for the number N(x) of
even numbers up to x that are sums of at most two primes: N(x) > x/18 for x at least 2. `Lemma7`
treats small x, `Lemma8` the middle range by the Cauchy-Schwarz inequality and Lemma 5, and
`Section9` with its later forms the large x, through Lemmas 9 to 15, with Lemmas 13 and 14 in the
weaker forms of `Lemma13LS`. `Table230Small` checks the values in displays (2.30) and (2.31) in the
kernel, except T(99989).

AI agents wrote the Lean code; it was checked by the Lean kernel. Binary Goldbach is open.
-/
