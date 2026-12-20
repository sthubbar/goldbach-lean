module

public import LeanLab.ExceptionalSet.KnapowskiSquareCount
public import LeanLab.ExceptionalSet.KnapowskiDisplay36
public import LeanLab.ExceptionalSet.Prachar362
public import LeanLab.ExceptionalSet.KnapowskiLemmaI1129
public import LeanLab.ExceptionalSet.KnapowskiSec7Small1129
public import LeanLab.ExceptionalSet.PrincipalZeroFree1129
public import LeanLab.ExceptionalSet.DeuringHeilbronnSplit1129
public import LeanLab.ExceptionalSet.SPLIT_knapowski_display72_1129
public import LeanLab.ExceptionalSet.RelativeMean779
public import LeanLab.ExceptionalSet.MV71SmallTheta
public import LeanLab.ExceptionalSet.GallagherWidth1129
public import LeanLab.ExceptionalSet.ShortSumsEffective1129
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib
public import LeanLab.ExceptionalSet.U1432MVNoExc

/-!
Brüdern and Perelli 1998, pages 358 to 364, displays 11 to 13 and 20 to 22.
Resolve the cases with a fixed signed margin before using the relative
estimate on page 364.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Finset
open DQDisplay21P0082 (singFactor twistedSing)
open DQLeafCoprimeSelected (singSeries)

open Real Filter
open BrudernPerelli1998 (F)
open U1539 (R1 calE nu)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open Decomp527a (divisorError)

/-- LEAF. Class MEDIUM. Brüdern and Perelli 1998, page 358 Lemma 3 and
page 364 case ii d. CONDITIONAL ON Gallagher 1970, page 336 display 27.
Use the relative mean on the small theta range of Montgomery and Vaughan
1975, page 366 display 7.1 tilde. The density and ineffective zero gap
come from the existing proofs. -/
theorem leaf_empty_product_relative_window_of_gallagher27
    (hRepulsion : ShortSumsExceptional1129.leaf_deuring_heilbronn_gallagher27_1129_statement) :
    leaf_empty_product_relative_window_statement :=
  relative_window_of_small_mv71
    (LeanLab.ExceptionalSet.MV71SmallTheta.mv_71_tilde_small
      (ShortSumsExceptional1129.prime_product_mv_short_sums_of_leaves1129 hRepulsion
        GallagherWidth1129.zero_sum_width_gallagher30_1129
        ShortSumsEffective1129.siegel_gallagher28_proved1129))

/-- LEAF. Class EASY. Knapowski 1962, page 176, last display, citing Prachar
page 362. The uniform character divisor-weight estimate supplies the exact
input for the real nonprincipal character. -/
theorem leaf_d72_prachar362_1129_proved :
    SplitKnapowskiDisplay72_1129.leaf_d72_prachar362_1129_statement := by
  refine ⟨30, Real.eulerMascheroniConstant, by norm_num, ?_⟩
  intro r hr χ hχ _ x hx
  letI : NeZero r := hr
  exact LeanLab.ExceptionalSet.Prachar362.uniform_character_divisor_weight χ hχ x hx

/-- LEAF. Class MEDIUM. Brüdern and Perelli 1998, page 364 case ii d.
CONDITIONAL ON the prime power estimate from Knapowski 1962,
pages 171 to 175, displays 2.5 and 3.6 through 6.3.
The selection on page 170 and the argument on pages 176 to 177 use
the existing contour calculation and the proved divisor sum. -/
theorem leaf_empty_product_relative_window_of_knapowski_sections
    (hPrimePowers : KnapowskiTuran1129.leaf_knapowski_sections3to6_1129_statement) :
    leaf_empty_product_relative_window_statement :=
  leaf_empty_product_relative_window_of_gallagher27
    (DeuringHeilbronnSplit1129.deuring_heilbronn_of_knapowski1129
      (PrincipalZeroFree1129.knapowski_single_modulus_of_two1129
        (KnapowskiTuran1129.knapowski_display64_of_lemma_i_and_sections1129
          KnapowskiLemmaI1129.knapowski_lemma_i1129 hPrimePowers)
        (KnapowskiSec7Small1129.knapowski_sections7to8_of_one1129
          (SplitKnapowskiDisplay72_1129.knapowski_display72_to_21_of_five1129
            SplitKnapowskiDisplay72_1129.leaf_d72_count_1129 leaf_d72_prachar362_1129_proved
            SplitKnapowskiDisplay72_1129.leaf_d72_mellin_1129
            SplitKnapowskiDisplay72_1129.leaf_d72_contour_shift_1129
            SplitKnapowskiDisplay72_1129.leaf_d72_shifted_bound_1129))))

/-- LEAF. Class MEDIUM. Brüdern and Perelli 1998, page 364 case ii d.
CONDITIONAL ON three estimates in Knapowski 1962, pages 172 to 175.
They are the contour identity, the far zero bound and the near zero count.
Display 3.6 and the Turán bound have checked proofs. -/
theorem leaf_empty_product_relative_window_of_knapowski_remaining
    (hContour : type_of% @KnapowskiSec36Split1129.leaf_knapowski_display41_42_1129)
    (hFar : type_of% @KnapowskiSec36Split1129.leaf_knapowski_display51_far_1129)
    (hNear : KnapowskiSec36Split1129.leaf_knapowski_lemma_iii_near_1129_statement) :
    leaf_empty_product_relative_window_statement :=
  leaf_empty_product_relative_window_of_knapowski_sections
    (KnapowskiSec36Split1129.knapowski_sections3to6_of_split1129
      PrincipalZeroFree1129.principal_zero_free1129 KnapowskiTuran1129.leaf_turan_second_main1129
      KnapowskiDisplay36.knapowski_display36_proved hContour hFar hNear)

/-- LEAF. Class EASY. Brüdern and Perelli 1998, page 364 case ii d.
CONDITIONAL ON the residue calculation and far-zero estimate from
Knapowski 1962, pages 172 to 175. The weighted near-zero count is proved. -/
theorem leaf_empty_product_relative_window_of_knapowski_contour_far
    (hContour : type_of% @KnapowskiSec36Split1129.leaf_knapowski_display41_42_1129)
    (hFar : type_of% @KnapowskiSec36Split1129.leaf_knapowski_display51_far_1129) :
    leaf_empty_product_relative_window_statement :=
  leaf_empty_product_relative_window_of_knapowski_remaining hContour hFar
    KnapowskiSquareCount.knapowski_near_zeros_proved

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
