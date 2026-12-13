module

public import LeanLab.DtRS1998.DQ3Assembly

/-!
# Proof of the Deshouillers, te Riele and Saouter 1998 entry

`LeanLab/DtRS1998/DQ3Assembly.lean` proves `theorem2_of_table2_hyp`, Theorem 2 of
J.-M. Deshouillers, H. J. J. te Riele and Y. Saouter, New experimental results concerning the
Goldbach conjecture, ANTS-III, LNCS 1423 (1998), pages 204 to 215, page 206.

The first family, `i = 3, ..., 20`, is proved outright: `Decomp121b.first_family_proved` for
`i = 3, ..., 14`, and `Decomp121b.interval_75` to `interval_100` for `i = 15, ..., 20`, from
kernel-checked prime lists, window coverage certificates and Pocklington primality
certificates for the large primes. The second family, `i = 20, ..., 30`, is proved in
`DQ3Decisions.second_family_of_table2_hyp` from the single hypothesis `DtRSTable2Hyp`, the
Table 2 prime lists of page 214. The Lean code was written by AI agents, see `PORTING.md`; it
was checked by the Lean kernel.
-/
