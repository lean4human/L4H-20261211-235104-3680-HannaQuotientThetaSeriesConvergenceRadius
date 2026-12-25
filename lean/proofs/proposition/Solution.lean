import Mathlib
import Target

namespace L4H3680

private noncomputable def thetaPS : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    letI : Decidable (IsSquare n) := Classical.propDecidable (IsSquare n)
    if n = 0 then 1 else if IsSquare n then 2 else 0

private lemma coeff_thetaPS_zero : PowerSeries.coeff 0 thetaPS = 1 := by
  simp [thetaPS, PowerSeries.coeff_mk]

private lemma coeff_thetaPS_one : PowerSeries.coeff 1 thetaPS = 2 := by
  have h1 : IsSquare (1 : ℕ) := ⟨1, by ring⟩
  simp [thetaPS, PowerSeries.coeff_mk, h1]

private lemma coeff_thetaPS_nonneg (n : ℕ) : 0 ≤ PowerSeries.coeff n thetaPS := by
  simp only [thetaPS, PowerSeries.coeff_mk]
  split_ifs <;> omega

private lemma coeff_pow_eq_zero_of_lt {a : PowerSeries ℤ} (ha : PowerSeries.constantCoeff a = 0) :
    ∀ d n : ℕ, n < d → PowerSeries.coeff n (a ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · have ha0 : PowerSeries.coeff 0 a = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact ha
      rw [hx2, ha0, mul_zero]
    · have hx1 : x.1 < d := by omega
      rw [ih x.1 hx1, zero_mul]

private lemma coeff_pow_self {a : PowerSeries ℤ} (ha : PowerSeries.constantCoeff a = 0) :
    ∀ d : ℕ, PowerSeries.coeff d (a ^ d) = (PowerSeries.coeff 1 a) ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (d, 1)]
    · rw [ih, pow_succ]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · have ha0 : PowerSeries.coeff 0 a = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact ha
        rw [hx2, ha0, mul_zero]
      · by_cases hx2_1 : x.2 = 1
        · exfalso; apply hne; ext <;> omega
        · have hx1 : x.1 < d := by omega
          rw [coeff_pow_eq_zero_of_lt ha d x.1 hx1, zero_mul]
    · intro hnot
      exfalso; apply hnot; rw [Finset.HasAntidiagonal.mem_antidiagonal]

private lemma coeff_pow_succ {a : PowerSeries ℤ} (ha0 : PowerSeries.constantCoeff a = 0)
    (ha1 : PowerSeries.coeff 1 a = 1) :
    ∀ d : ℕ, PowerSeries.coeff (d + 1) (a ^ d) = (d : ℤ) * PowerSeries.coeff 2 a := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hmem1 : (d + 1, 1) ∈ Finset.HasAntidiagonal.antidiagonal (d + 2) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    have hmem2 : (d, 2) ∈ Finset.HasAntidiagonal.antidiagonal (d + 2) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
    have hsub : ({(d + 1, 1), (d, 2)} : Finset (ℕ × ℕ)) ⊆
        Finset.HasAntidiagonal.antidiagonal (d + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · have hne : (d + 1, 1) ≠ (d, 2) := by intro h; cases h
      rw [Finset.sum_pair hne, ih, ha1, mul_one, coeff_pow_self ha0 d, ha1, one_pow, one_mul]
      push_cast; ring
    · intro x hx hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hx2 : x.2 = 0
      · have h0 : PowerSeries.coeff 0 a = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact ha0
        rw [hx2, h0, mul_zero]
      · by_cases hx2_1 : x.2 = 1
        · exfalso; apply hnot.1; ext <;> omega
        · by_cases hx2_2 : x.2 = 2
          · exfalso; apply hnot.2; ext <;> omega
          · have hx1 : x.1 < d := by omega
            rw [coeff_pow_eq_zero_of_lt ha0 d x.1 hx1, zero_mul]

private lemma coeff_subst_eq_sum {a : PowerSeries ℤ} (ha : PowerSeries.constantCoeff a = 0)
    (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst a f) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff n (a ^ d) := by
  have hhas : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have h1 := PowerSeries.coeff_subst hhas f (Finsupp.single () n)
  change PowerSeries.coeff n (PowerSeries.subst a f) =
      ∑ᶠ d : ℕ, PowerSeries.coeff d f * PowerSeries.coeff n (a ^ d) at h1
  rw [h1, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  intro d hd
  simp only [Function.mem_support, ne_eq] at hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hle
  push Not at hle
  apply hd
  rw [coeff_pow_eq_zero_of_lt ha d n (by omega), mul_zero]

private lemma coeff_pow_congr {a b : PowerSeries ℤ} {n : ℕ}
    (h : ∀ m ≤ n, PowerSeries.coeff m a = PowerSeries.coeff m b) :
    ∀ d m, m ≤ n → PowerSeries.coeff m (a ^ d) = PowerSeries.coeff m (b ^ d) := by
  intro d
  induction d with
  | zero => intro m _; rfl
  | succ d ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

private lemma coeff_subst_congr {a b f g : PowerSeries ℤ} {n : ℕ}
    (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0)
    (hab : ∀ m ≤ n, PowerSeries.coeff m a = PowerSeries.coeff m b)
    (hfg : ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m g) :
    ∀ m ≤ n, PowerSeries.coeff m (PowerSeries.subst a f) = PowerSeries.coeff m (PowerSeries.subst b g) := by
  intro m hm
  rw [coeff_subst_eq_sum ha, coeff_subst_eq_sum hb]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [hfg d (by omega), coeff_pow_congr hab d m hm]

private lemma coeff_pow_nonneg {a : PowerSeries ℤ} (ha : ∀ n, 0 ≤ PowerSeries.coeff n a) :
    ∀ d n, 0 ≤ PowerSeries.coeff n (a ^ d) := by
  intro d
  induction d with
  | zero =>
    intro n
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> omega
  | succ d ih =>
    intro n
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) (ha x.2)

private lemma coeff_subst_nonneg {a f : PowerSeries ℤ}
    (ha0 : PowerSeries.constantCoeff a = 0)
    (ha : ∀ n, 0 ≤ PowerSeries.coeff n a)
    (hf : ∀ n, 0 ≤ PowerSeries.coeff n f) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (PowerSeries.subst a f) := by
  rw [coeff_subst_eq_sum ha0]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (hf d) (coeff_pow_nonneg ha d n)

private lemma constantCoeff_subst_of_zero {a : PowerSeries ℤ}
    (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries ℤ) :
    PowerSeries.constantCoeff (PowerSeries.subst a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_subst_eq_sum ha]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private noncomputable def gCoeff : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    let gPrev : PowerSeries ℤ :=
      PowerSeries.mk fun m => if _ : m < n + 1 then gCoeff m else 0
    PowerSeries.coeff n (PowerSeries.subst (PowerSeries.subst gPrev gPrev) thetaPS)

private noncomputable def gPS : PowerSeries ℤ :=
  PowerSeries.mk gCoeff

private lemma constantCoeff_gPS : PowerSeries.constantCoeff gPS = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, gPS, PowerSeries.coeff_mk, gCoeff]

private lemma gPS_eq :
    gPS = PowerSeries.X * PowerSeries.subst (PowerSeries.subst gPS gPS) thetaPS := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_gPS]
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    rw [gPS, PowerSeries.coeff_mk, gCoeff]
    set gPrev : PowerSeries ℤ :=
      PowerSeries.mk fun m => if _ : m < n + 1 then gCoeff m else 0
    have hprev0 : PowerSeries.constantCoeff gPrev = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
      simp [gCoeff]
    have hagree : ∀ m ≤ n, PowerSeries.coeff m gPrev = PowerSeries.coeff m gPS := by
      intro m hm
      rw [PowerSeries.coeff_mk, gPS, PowerSeries.coeff_mk]
      have hlt : m < n + 1 := by omega
      simp [hlt]
    have hgg0_prev : PowerSeries.constantCoeff (PowerSeries.subst gPrev gPrev) = 0 := by
      rw [constantCoeff_subst_of_zero hprev0, hprev0]
    have hgg0 : PowerSeries.constantCoeff (PowerSeries.subst gPS gPS) = 0 := by
      rw [constantCoeff_subst_of_zero constantCoeff_gPS, constantCoeff_gPS]
    have hgg_agree : ∀ m ≤ n, PowerSeries.coeff m (PowerSeries.subst gPrev gPrev) =
        PowerSeries.coeff m (PowerSeries.subst gPS gPS) :=
      coeff_subst_congr hprev0 constantCoeff_gPS hagree hagree
    exact coeff_subst_congr hgg0_prev hgg0 hgg_agree (fun _ _ => rfl) n le_rfl

private lemma coeff_gPS_nonneg : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n gPS := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_gPS]
    | succ n =>
      rw [gPS, PowerSeries.coeff_mk, gCoeff]
      set gPrev : PowerSeries ℤ :=
        PowerSeries.mk fun m => if _ : m < n + 1 then gCoeff m else 0
      have hprev0 : PowerSeries.constantCoeff gPrev = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
        simp [gCoeff]
      have hprev_nn : ∀ m, 0 ≤ PowerSeries.coeff m gPrev := by
        intro m
        rw [PowerSeries.coeff_mk]
        split_ifs with hlt
        · have := ih m hlt
          rwa [gPS, PowerSeries.coeff_mk] at this
        · exact le_rfl
      have hgg0 : PowerSeries.constantCoeff (PowerSeries.subst gPrev gPrev) = 0 := by
        rw [constantCoeff_subst_of_zero hprev0, hprev0]
      have hgg_nn : ∀ m, 0 ≤ PowerSeries.coeff m (PowerSeries.subst gPrev gPrev) :=
        fun m => coeff_subst_nonneg hprev0 hprev_nn hprev_nn m
      exact coeff_subst_nonneg hgg0 hgg_nn coeff_thetaPS_nonneg n

private lemma coeff_gPS_one : PowerSeries.coeff 1 gPS = 1 := by
  rw [gPS_eq, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
  have hgg0 : PowerSeries.constantCoeff (PowerSeries.subst gPS gPS) = 0 := by
    rw [constantCoeff_subst_of_zero constantCoeff_gPS, constantCoeff_gPS]
  rw [constantCoeff_subst_of_zero hgg0, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_thetaPS_zero]

private lemma coeff_gPS_two : PowerSeries.coeff 2 gPS = 2 := by
  rw [gPS_eq, PowerSeries.coeff_succ_X_mul]
  have hgg0 : PowerSeries.constantCoeff (PowerSeries.subst gPS gPS) = 0 := by
    rw [constantCoeff_subst_of_zero constantCoeff_gPS, constantCoeff_gPS]
  rw [coeff_subst_eq_sum hgg0, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : PowerSeries.coeff 1 (PowerSeries.subst gPS gPS) = 1 := by
    rw [coeff_subst_eq_sum constantCoeff_gPS, Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_gPS_one]
  simp [coeff_thetaPS_one, h1]

private lemma subst_injective_of_coeff_one {a : PowerSeries ℤ}
    (ha0 : PowerSeries.constantCoeff a = 0) (ha1 : PowerSeries.coeff 1 a = 1) :
    Function.Injective (PowerSeries.subst a : PowerSeries ℤ → PowerSeries ℤ) := by
  intro f g hfg
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcoeff := congrArg (PowerSeries.coeff n) hfg
    rw [coeff_subst_eq_sum ha0, coeff_subst_eq_sum ha0, Finset.sum_range_succ, Finset.sum_range_succ] at hcoeff
    have hlt : ∑ d ∈ Finset.range n, PowerSeries.coeff d f * PowerSeries.coeff n (a ^ d) =
        ∑ d ∈ Finset.range n, PowerSeries.coeff d g * PowerSeries.coeff n (a ^ d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [ih d hd]
    rw [hlt, coeff_pow_self ha0 n, ha1, one_pow, mul_one, mul_one] at hcoeff
    exact add_left_cancel hcoeff

private noncomputable def APS : PowerSeries ℤ :=
  PowerSeries.subst gPS thetaPS

private lemma constantCoeff_APS : PowerSeries.constantCoeff APS = 1 := by
  rw [APS, constantCoeff_subst_of_zero constantCoeff_gPS,
    ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_thetaPS_zero]

private lemma APS_defines :
    PowerSeries.constantCoeff APS = 1 ∧
      APS.subst (PowerSeries.X * PowerSeries.invOfUnit APS 1) = thetaPS := by
  refine ⟨constantCoeff_APS, ?_⟩
  set B : PowerSeries ℤ := PowerSeries.X * PowerSeries.invOfUnit APS 1
  have hg_has : PowerSeries.HasSubst gPS := PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_gPS
  have hB0 : PowerSeries.constantCoeff B = 0 := by simp [B]
  have hB_has : PowerSeries.HasSubst B := PowerSeries.HasSubst.of_constantCoeff_zero hB0
  have hg_eq_XA : gPS = PowerSeries.X * PowerSeries.subst gPS APS := by
    rw [APS]
    have hcomp := congrFun (PowerSeries.subst_comp_subst hg_has hg_has) thetaPS
    dsimp only [Function.comp_apply] at hcomp
    rw [hcomp]
    exact gPS_eq
  have hB_subst_g : PowerSeries.subst gPS B = PowerSeries.X := by
    rw [show B = PowerSeries.X * PowerSeries.invOfUnit APS 1 from rfl,
      PowerSeries.subst_mul hg_has, PowerSeries.subst_X hg_has]
    calc gPS * PowerSeries.subst gPS (PowerSeries.invOfUnit APS 1)
        = (PowerSeries.X * PowerSeries.subst gPS APS) * PowerSeries.subst gPS (PowerSeries.invOfUnit APS 1) := by
            rw [← hg_eq_XA]
      _ = PowerSeries.X * (PowerSeries.subst gPS APS * PowerSeries.subst gPS (PowerSeries.invOfUnit APS 1)) := by
            ring
      _ = PowerSeries.X * PowerSeries.subst gPS (APS * PowerSeries.invOfUnit APS 1) := by
            rw [← PowerSeries.subst_mul hg_has]
      _ = PowerSeries.X * PowerSeries.subst gPS 1 := by
            rw [PowerSeries.mul_invOfUnit APS 1 (by simpa using constantCoeff_APS)]
      _ = PowerSeries.X := by
            rw [show (1 : PowerSeries ℤ) = PowerSeries.C 1 from rfl, PowerSeries.subst_C]
            simp
  apply subst_injective_of_coeff_one constantCoeff_gPS coeff_gPS_one
  have hcomp := congrFun (PowerSeries.subst_comp_subst hB_has hg_has) APS
  dsimp only [Function.comp_apply] at hcomp
  change PowerSeries.subst gPS (PowerSeries.subst B APS) = PowerSeries.subst gPS thetaPS
  rw [hcomp, hB_subst_g, PowerSeries.X_subst, APS]

private lemma invOfUnit_coeff_congr {A1 A2 : PowerSeries ℤ}
    (h1 : PowerSeries.constantCoeff A1 = 1) (h2 : PowerSeries.constantCoeff A2 = 1)
    {n : ℕ} (hA : ∀ k < n, PowerSeries.coeff k A1 = PowerSeries.coeff k A2) :
    ∀ k < n, PowerSeries.coeff k (PowerSeries.invOfUnit A1 1) =
      PowerSeries.coeff k (PowerSeries.invOfUnit A2 1) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hm1 := congrArg (PowerSeries.coeff k) (PowerSeries.mul_invOfUnit A1 1 (by simpa using h1))
    have hm2 := congrArg (PowerSeries.coeff k) (PowerSeries.mul_invOfUnit A2 1 (by simpa using h2))
    have heq : PowerSeries.coeff k (A1 * PowerSeries.invOfUnit A1 1) =
        PowerSeries.coeff k (A2 * PowerSeries.invOfUnit A2 1) := hm1.trans hm2.symm
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at heq
    have hmem : (0, k) ∈ Finset.HasAntidiagonal.antidiagonal k := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at heq
    have hrest :
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 A1 * PowerSeries.coeff x.2 (PowerSeries.invOfUnit A1 1) =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 A2 * PowerSeries.coeff x.2 (PowerSeries.invOfUnit A2 1) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hx1_pos : 0 < x.1 := by
        by_contra h0
        apply hx.1
        ext <;> omega
      rw [hA x.1 (by omega), ih x.2 (by omega) (by omega)]
    rw [hrest] at heq
    have h0_1 : PowerSeries.coeff 0 A1 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact h1
    have h0_2 : PowerSeries.coeff 0 A2 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact h2
    simp only [h0_1, h0_2, one_mul] at heq
    exact add_right_cancel heq

private lemma defines_unique {A1 A2 : PowerSeries ℤ}
    (h1 : PowerSeries.constantCoeff A1 = 1 ∧ A1.subst (PowerSeries.X * PowerSeries.invOfUnit A1 1) = thetaPS)
    (h2 : PowerSeries.constantCoeff A2 = 1 ∧ A2.subst (PowerSeries.X * PowerSeries.invOfUnit A2 1) = thetaPS) :
    A1 = A2 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, h1.1, h2.1]
    | succ n =>
      set B1 : PowerSeries ℤ := PowerSeries.X * PowerSeries.invOfUnit A1 1
      set B2 : PowerSeries ℤ := PowerSeries.X * PowerSeries.invOfUnit A2 1
      have hB1_0 : PowerSeries.constantCoeff B1 = 0 := by simp [B1]
      have hB2_0 : PowerSeries.constantCoeff B2 = 0 := by simp [B2]
      have hinv := invOfUnit_coeff_congr h1.1 h2.1 ih
      have hB_eq : ∀ m ≤ n + 1, PowerSeries.coeff m B1 = PowerSeries.coeff m B2 := by
        intro m hm
        cases m with
        | zero => simp [B1, B2]
        | succ m =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
          exact hinv m (by omega)
      have hB1_1 : PowerSeries.coeff 1 B1 = 1 := by
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
        simp
      have hB2_1 : PowerSeries.coeff 1 B2 = 1 := by
        rw [← hB_eq 1 (by omega), hB1_1]
      have hsub : PowerSeries.coeff (n + 1) (PowerSeries.subst B1 A1) =
          PowerSeries.coeff (n + 1) (PowerSeries.subst B2 A2) := by
        rw [h1.2, h2.2]
      rw [coeff_subst_eq_sum hB1_0, coeff_subst_eq_sum hB2_0] at hsub
      rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1)] at hsub
      have hlt : ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d A1 * PowerSeries.coeff (n + 1) (B1 ^ d) =
          ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d A2 * PowerSeries.coeff (n + 1) (B2 ^ d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_range] at hd
        rw [ih d hd, coeff_pow_congr hB_eq d (n + 1) le_rfl]
      rw [hlt, coeff_pow_self hB1_0, coeff_pow_self hB2_0, hB1_1, hB2_1, one_pow, mul_one, mul_one] at hsub
      exact add_left_cancel hsub

private lemma coeff_gPS_step (n : ℕ) (hn : 2 ≤ n) :
    4 * ((n - 1 : ℕ) : ℤ) * PowerSeries.coeff (n - 1) gPS ≤ PowerSeries.coeff (n + 1) gPS := by
  conv_rhs => rw [gPS_eq]
  rw [PowerSeries.coeff_succ_X_mul]
  have hgg0 : PowerSeries.constantCoeff (PowerSeries.subst gPS gPS) = 0 := by
    rw [constantCoeff_subst_of_zero constantCoeff_gPS, constantCoeff_gPS]
  have hgg_nn : ∀ m, 0 ≤ PowerSeries.coeff m (PowerSeries.subst gPS gPS) :=
    fun m => coeff_subst_nonneg constantCoeff_gPS coeff_gPS_nonneg coeff_gPS_nonneg m
  rw [coeff_subst_eq_sum hgg0]
  have hmem1 : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hle1 : PowerSeries.coeff 1 thetaPS * PowerSeries.coeff n ((PowerSeries.subst gPS gPS) ^ 1) ≤
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d thetaPS * PowerSeries.coeff n ((PowerSeries.subst gPS gPS) ^ d) := by
    exact Finset.single_le_sum (fun d _ => mul_nonneg (coeff_thetaPS_nonneg d) (coeff_pow_nonneg hgg_nn d n)) hmem1
  rw [coeff_thetaPS_one, pow_one] at hle1
  have hle2 : PowerSeries.coeff (n - 1) gPS * PowerSeries.coeff n (gPS ^ (n - 1)) ≤
      PowerSeries.coeff n (PowerSeries.subst gPS gPS) := by
    rw [coeff_subst_eq_sum constantCoeff_gPS]
    have hmem : n - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    exact Finset.single_le_sum (fun d _ => mul_nonneg (coeff_gPS_nonneg d) (coeff_pow_nonneg coeff_gPS_nonneg d n)) hmem
  have hpow : PowerSeries.coeff ((n - 1) + 1) (gPS ^ (n - 1)) = ((n - 1 : ℕ) : ℤ) * 2 := by
    rw [coeff_pow_succ constantCoeff_gPS coeff_gPS_one (n - 1), coeff_gPS_two]
  rw [show (n - 1) + 1 = n by omega] at hpow
  rw [hpow] at hle2
  linarith

private lemma coeff_APS_ge_two_gPS (n : ℕ) (hn : 1 ≤ n) :
    2 * PowerSeries.coeff n gPS ≤ PowerSeries.coeff n APS := by
  rw [APS, coeff_subst_eq_sum constantCoeff_gPS]
  have hmem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (fun d _ => mul_nonneg (coeff_thetaPS_nonneg d) (coeff_pow_nonneg coeff_gPS_nonneg d n)) hmem
  rw [coeff_thetaPS_one, pow_one] at hle
  exact hle

private lemma coeff_gPS_odd_pos (m : ℕ) : 0 < PowerSeries.coeff (2 * m + 1) gPS := by
  induction m with
  | zero =>
    simp [coeff_gPS_one]
  | succ m ih =>
    have hstep := coeff_gPS_step (2 * m + 2) (by omega)
    have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    have hadd : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
    rw [hsub, hadd] at hstep
    have hpos : (0 : ℤ) < 4 * ((2 * m + 1 : ℕ) : ℤ) := by positivity
    nlinarith

private lemma not_summable_of_pos (r : ℝ) (hr : 0 < r) :
    ¬ Summable (fun n : ℕ => |((PowerSeries.coeff n APS : ℤ) : ℝ)| * r ^ n) := by
  intro hsum
  have htend : Filter.Tendsto (fun n : ℕ => |((PowerSeries.coeff n APS : ℤ) : ℝ)| * r ^ n)
      Filter.atTop (nhds 0) := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * r ^ 2))
  have hbound : ∀ k : ℕ,
      ((PowerSeries.coeff (2 * N + 1) gPS : ℤ) : ℝ) * r ^ (2 * N + 1) ≤
      ((PowerSeries.coeff (2 * (N + k) + 1) gPS : ℤ) : ℝ) * r ^ (2 * (N + k) + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := coeff_gPS_step (2 * (N + k) + 2) (by omega)
      have hsub : 2 * (N + k) + 2 - 1 = 2 * (N + k) + 1 := by omega
      have hadd : 2 * (N + k) + 2 + 1 = 2 * (N + (k + 1)) + 1 := by omega
      rw [hsub, hadd] at hstep
      have hstepR : (4 * ((2 * (N + k) + 1 : ℕ) : ℝ)) *
          ((PowerSeries.coeff (2 * (N + k) + 1) gPS : ℤ) : ℝ) ≤
          ((PowerSeries.coeff (2 * (N + (k + 1)) + 1) gPS : ℤ) : ℝ) := by
        exact_mod_cast hstep
      have h1le : (1 : ℝ) ≤ 4 * ((2 * (N + k) + 1 : ℕ) : ℝ) * r ^ 2 := by
        have hN' : (N : ℝ) ≤ ((2 * (N + k) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N ≤ 2 * (N + k) + 1)
        have h1 : 1 < 4 * (N : ℝ) * r ^ 2 := by
          have hr2 : 0 < 4 * r ^ 2 := by positivity
          have := (div_lt_iff₀ hr2).mp hN
          linarith
        nlinarith [sq_nonneg r]
      have hgnn : (0 : ℝ) ≤ ((PowerSeries.coeff (2 * (N + k) + 1) gPS : ℤ) : ℝ) := by
        exact_mod_cast coeff_gPS_nonneg (2 * (N + k) + 1)
      have hpow : r ^ (2 * (N + (k + 1)) + 1) = r ^ (2 * (N + k) + 1) * r ^ 2 := by
        rw [← pow_add]; congr 1
      have hrp : 0 ≤ r ^ (2 * (N + k) + 1) := by positivity
      calc ((PowerSeries.coeff (2 * N + 1) gPS : ℤ) : ℝ) * r ^ (2 * N + 1)
          ≤ ((PowerSeries.coeff (2 * (N + k) + 1) gPS : ℤ) : ℝ) * r ^ (2 * (N + k) + 1) := ih
        _ = 1 * (((PowerSeries.coeff (2 * (N + k) + 1) gPS : ℤ) : ℝ) * r ^ (2 * (N + k) + 1)) := by ring
        _ ≤ (4 * ((2 * (N + k) + 1 : ℕ) : ℝ) * r ^ 2) *
              (((PowerSeries.coeff (2 * (N + k) + 1) gPS : ℤ) : ℝ) * r ^ (2 * (N + k) + 1)) := by
            exact mul_le_mul_of_nonneg_right h1le (mul_nonneg hgnn hrp)
        _ = ((4 * ((2 * (N + k) + 1 : ℕ) : ℝ)) *
              ((PowerSeries.coeff (2 * (N + k) + 1) gPS : ℤ) : ℝ)) *
              (r ^ (2 * (N + k) + 1) * r ^ 2) := by ring
        _ ≤ ((PowerSeries.coeff (2 * (N + (k + 1)) + 1) gPS : ℤ) : ℝ) *
              r ^ (2 * (N + (k + 1)) + 1) := by
            rw [hpow]
            exact mul_le_mul_of_nonneg_right hstepR (by positivity)
  set c : ℝ := ((PowerSeries.coeff (2 * N + 1) gPS : ℤ) : ℝ) * r ^ (2 * N + 1)
  have hc : 0 < c := by
    have hgpos : (0 : ℝ) < ((PowerSeries.coeff (2 * N + 1) gPS : ℤ) : ℝ) := by
      exact_mod_cast coeff_gPS_odd_pos N
    positivity
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend c hc
  set n := 2 * (N + M) + 1
  have hnM : M ≤ n := by omega
  have hdist := hM n hnM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hAge : (2 : ℝ) * ((PowerSeries.coeff n gPS : ℤ) : ℝ) ≤ ((PowerSeries.coeff n APS : ℤ) : ℝ) := by
    exact_mod_cast coeff_APS_ge_two_gPS n (by omega)
  have hgpos : (0 : ℝ) ≤ ((PowerSeries.coeff n gPS : ℤ) : ℝ) := by
    exact_mod_cast coeff_gPS_nonneg n
  have hge : c ≤ |((PowerSeries.coeff n APS : ℤ) : ℝ)| * r ^ n := by
    have h1 : c ≤ ((PowerSeries.coeff n gPS : ℤ) : ℝ) * r ^ n := hbound M
    have h2 : ((PowerSeries.coeff n gPS : ℤ) : ℝ) * r ^ n ≤
        ((PowerSeries.coeff n APS : ℤ) : ℝ) * r ^ n := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : ((PowerSeries.coeff n APS : ℤ) : ℝ) ≤ |((PowerSeries.coeff n APS : ℤ) : ℝ)| :=
      le_abs_self _
    have h4 : ((PowerSeries.coeff n APS : ℤ) : ℝ) * r ^ n ≤
        |((PowerSeries.coeff n APS : ℤ) : ℝ)| * r ^ n :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  linarith

end L4H3680

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨⟨L4H3680.APS, L4H3680.APS_defines, fun A hA => L4H3680.defines_unique hA L4H3680.APS_defines⟩, ?_⟩
  intro A hA
  have hEq : A = L4H3680.APS := L4H3680.defines_unique hA L4H3680.APS_defines
  rw [hEq]
  refine ⟨?_, ?_⟩
  · intro r hr
    by_contra hlt
    push Not at hlt
    exact L4H3680.not_summable_of_pos r hlt hr.2
  · intro b hb
    apply hb
    refine ⟨le_rfl, ?_⟩
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    rw [zero_pow hn, mul_zero]
