module

public import LeanLab.PlattTrudgian2014.HalfBridge421
public import LeanLab.PlattTrudgian2014.LambdaPrintedFalse

/-!
# Proof of the Platt and Trudgian 2014, the bound for λ under GRH entry

`LeanLab/PlattTrudgian2014/HalfBridge421.lean` proves `pt_lambda_GRH_proved421`, the bound of D.
Platt and T. Trudgian, arXiv 1404.5669, Section 3, at c = 1/2, by the method of Pintz and Ruzsa: a
high moment of a trigonometric polynomial is compared with a finite transfer computation, whose
certificate the kernel checks in exact arithmetic. `LambdaPrintedFalse.lean` proves
`not_lambdaOKPrinted`: with the exponent printed in display (5) the claim fails, because the sum is
large on an interval near 0.

AI agents wrote the Lean code; it was checked by the Lean kernel. Binary Goldbach is open.
-/
