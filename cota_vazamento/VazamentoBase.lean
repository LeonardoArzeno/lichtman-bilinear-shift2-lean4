/-
# Base da cota do vazamento: Vaughan com Möbius áspero, a extração no vazamento, Bonferroni
  (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".
  Este arquivo traz as identidades exatas que a parte com Λ usa.

DEFINIÇÕES
  aspero z n      : n ≠ 0 e todo primo de n é maior que z.
  Rz z            : função aritmética indicadora dos z-ásperos.
  nuZ z = μ·Rz z, LamZ z = Λ·Rz z, LogZ z = log·Rz z   (produtos ponto a ponto).
  corteAF f P     : f restrita aos n com P n.
  gV h N          : Σ_{k·d = N} h(k)·μ(d)   (de MostradoresNucleo.lean; o vazamento usa h = corte).

O QUE ESTÁ PROVADO (sem hipótese)
  * `nuZ_mul_Rz`  : nuZ z * Rz z = 1 (convolução de Dirichlet).
  * `LamZ_eq`     : LamZ z = nuZ z * LogZ z.      * `LogZ_eq` : LogZ z = LamZ z * Rz z.
  * `vaughan`     : para todo W,
        LamZ = Λ_≤ + a * LogZ − a * Λ_≤ * Rz + b * Λ_> * Rz,
     com a = nuZ em n ≤ W, b = nuZ em n > W, Λ_≤ = LamZ em n ≤ W, Λ_> = LamZ em n > W.
  * `gV_mul_primo`: se h(k) = 0 para k ≥ Y, p primo, p ≥ Y, p ∤ v, então gV h (p·v) = −gV h v.
  * `gV_extrai`   : para um conjunto S de primos ≥ Y que não dividem w,
        gV h ((∏ S)·w) = (−1)^|S| · gV h w.
  * `abs_gV_le`   : |gV h N| ≤ H · #{k | N : k < Y} se |h| ≤ H e h(k) = 0 para k ≥ Y.
  * `bonferroni`  : |1[U = ∅] − Σ_{T ⊆ U, |T| ≤ R} (−1)^|T|| ≤ #{T ⊆ U : |T| = R + 1}.
-/
import CorteSuave
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "μ" => ArithmeticFunction.moebius
local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. Aspereza -/

/-- `n` é `z`-áspero: `n ≠ 0` e todo primo de `n` é maior que `z`. -/
def aspero (z : ℝ) (n : ℕ) : Prop := n ≠ 0 ∧ ∀ p ∈ n.primeFactors, z < (p : ℝ)

noncomputable instance (z : ℝ) : DecidablePred (aspero z) := fun n => by
  unfold aspero; infer_instance

theorem aspero_mul {z : ℝ} {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    aspero z (d * e) ↔ aspero z d ∧ aspero z e := by
  unfold aspero
  rw [Nat.primeFactors_mul hd he]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨⟨hd, fun p hp => h p (Finset.mem_union_left _ hp)⟩,
      ⟨he, fun p hp => h p (Finset.mem_union_right _ hp)⟩⟩
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    refine ⟨mul_ne_zero hd he, fun p hp => ?_⟩
    rcases Finset.mem_union.mp hp with h | h
    · exact h1 p h
    · exact h2 p h

theorem aspero_one (z : ℝ) : aspero z 1 := ⟨one_ne_zero, by simp⟩

/-- A indicadora dos `z`-ásperos, como função aritmética. -/
noncomputable def Rz (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if aspero z n then 1 else 0, by simp [aspero]⟩

theorem Rz_apply (z : ℝ) (n : ℕ) : Rz z n = if aspero z n then 1 else 0 := rfl

theorem Rz_mul {z : ℝ} {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    Rz z (d * e) = Rz z d * Rz z e := by
  simp only [Rz_apply, aspero_mul hd he]
  by_cases h1 : aspero z d <;> by_cases h2 : aspero z e <;> simp [h1, h2]

theorem Rz_nonneg (z : ℝ) (n : ℕ) : 0 ≤ Rz z n := by
  rw [Rz_apply]; split_ifs <;> norm_num

theorem Rz_le_one (z : ℝ) (n : ℕ) : Rz z n ≤ 1 := by
  rw [Rz_apply]; split_ifs <;> norm_num

/-- Möbius áspero `ν = μ·R_z`. -/
noncomputable def nuZ (z : ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.pmul (μ : ArithmeticFunction ℝ) (Rz z)

/-- `Λ_z = Λ·R_z`. -/
noncomputable def LamZ (z : ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.pmul (Λ : ArithmeticFunction ℝ) (Rz z)

/-- `log·R_z`. -/
noncomputable def LogZ (z : ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.pmul ArithmeticFunction.log (Rz z)

theorem nuZ_apply (z : ℝ) (n : ℕ) : nuZ z n = (μ n : ℝ) * Rz z n := by
  simp [nuZ, ArithmeticFunction.pmul_apply]

theorem LamZ_apply (z : ℝ) (n : ℕ) : LamZ z n = Λ n * Rz z n := by
  simp [LamZ, ArithmeticFunction.pmul_apply]

theorem LogZ_apply (z : ℝ) (n : ℕ) : LogZ z n = Real.log n * Rz z n := by
  simp [LogZ, ArithmeticFunction.pmul_apply]

/-- Para `x` no divisorsAntidiagonal de `n`, `R_z(x.1)·R_z(x.2) = R_z(n)`. -/
theorem soma_Rz (z : ℝ) (n : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ n.divisorsAntidiagonal, f x * (Rz z x.1 * Rz z x.2)
      = Rz z n * ∑ x ∈ n.divisorsAntidiagonal, f x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hx'; exact hx'.2 hx'.1.symm
  have h2 : x.2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hx'; exact hx'.2 hx'.1.symm
  rw [← Rz_mul h1 h2, hx'.1]
  ring

theorem nuZ_mul_Rz (z : ℝ) : nuZ z * Rz z = 1 := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  have e : ∀ x ∈ n.divisorsAntidiagonal, nuZ z x.1 * Rz z x.2
      = (μ x.1 : ℝ) * (Rz z x.1 * Rz z x.2) := by
    intro x _; rw [nuZ_apply]; ring
  rw [Finset.sum_congr rfl e, soma_Rz]
  have hm : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ)
      = ((μ : ArithmeticFunction ℝ) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    have h2 : x.2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hx'; exact hx'.2 hx'.1.symm
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, h2]
  rw [hm, ArithmeticFunction.coe_moebius_mul_coe_zeta]
  by_cases h1 : n = 1
  · subst h1; simp [Rz_apply, aspero_one]
  · simp [ArithmeticFunction.one_apply_ne h1]

theorem LamZ_eq (z : ℝ) : LamZ z = nuZ z * LogZ z := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  have e : ∀ x ∈ n.divisorsAntidiagonal, nuZ z x.1 * LogZ z x.2
      = ((μ x.1 : ℝ) * Real.log x.2) * (Rz z x.1 * Rz z x.2) := by
    intro x _; rw [nuZ_apply, LogZ_apply]; ring
  rw [Finset.sum_congr rfl e, soma_Rz, LamZ_apply, mul_comm]
  congr 1
  have := congrArg (fun F : ArithmeticFunction ℝ => F n)
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply,
    ArithmeticFunction.intCoe_apply] at this
  rw [this]

theorem LogZ_eq (z : ℝ) : LogZ z = LamZ z * Rz z := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  have e : ∀ x ∈ n.divisorsAntidiagonal, LamZ z x.1 * Rz z x.2
      = (Λ x.1 : ℝ) * (Rz z x.1 * Rz z x.2) := by
    intro x _; rw [LamZ_apply]; ring
  rw [Finset.sum_congr rfl e, soma_Rz, LogZ_apply, mul_comm]
  congr 1
  have := congrArg (fun F : ArithmeticFunction ℝ => F n) ArithmeticFunction.vonMangoldt_mul_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have h2 : x.2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hx'; exact hx'.2 hx'.1.symm
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, h2]

/-- Restrição de uma função aritmética aos `n` com `P n`. -/
noncomputable def corteAF (f : ArithmeticFunction ℝ) (P : ℕ → Prop) [DecidablePred P] :
    ArithmeticFunction ℝ :=
  ⟨fun n => if P n then f n else 0, by simp⟩

theorem corteAF_apply (f : ArithmeticFunction ℝ) (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    corteAF f P n = if P n then f n else 0 := rfl

noncomputable instance (W : ℝ) : DecidablePred (fun n : ℕ => (n : ℝ) ≤ W) := fun _ =>
  inferInstance

noncomputable instance (W : ℝ) : DecidablePred (fun n : ℕ => W < (n : ℝ)) := fun _ =>
  inferInstance

/-- Os quatro pedaços de Vaughan. -/
noncomputable def aV (z W : ℝ) : ArithmeticFunction ℝ := corteAF (nuZ z) (fun n => (n : ℝ) ≤ W)
noncomputable def bV (z W : ℝ) : ArithmeticFunction ℝ := corteAF (nuZ z) (fun n => W < (n : ℝ))
noncomputable def LamLe (z W : ℝ) : ArithmeticFunction ℝ :=
  corteAF (LamZ z) (fun n => (n : ℝ) ≤ W)
noncomputable def LamGt (z W : ℝ) : ArithmeticFunction ℝ :=
  corteAF (LamZ z) (fun n => W < (n : ℝ))

theorem aV_add_bV (z W : ℝ) : aV z W + bV z W = nuZ z := by
  ext n
  simp only [add_apply, aV, bV, corteAF_apply]
  by_cases h : (n : ℝ) ≤ W
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem LamLe_add_LamGt (z W : ℝ) : LamLe z W + LamGt z W = LamZ z := by
  ext n
  simp only [add_apply, LamLe, LamGt, corteAF_apply]
  by_cases h : (n : ℝ) ≤ W
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- **Identidade de Vaughan com Möbius áspero** (Λ_z = Λ·R_z):
`Λ_z = Λ_≤ + a * (log·R_z) − a * Λ_≤ * R_z + b * Λ_> * R_z`. -/
theorem vaughan (z W : ℝ) :
    LamZ z = LamLe z W + aV z W * LogZ z - aV z W * LamLe z W * Rz z
      + bV z W * LamGt z W * Rz z := by
  have h1 := nuZ_mul_Rz z
  have h2 := LamZ_eq z
  have h3 := LogZ_eq z
  have h4 := aV_add_bV z W
  have h5 := LamLe_add_LamGt z W
  linear_combination h2 - LogZ z * h4 + bV z W * h3 - bV z W * Rz z * h5
    + LamLe z W * Rz z * h4 + LamLe z W * h1

/-! ## 2. O vazamento: a extração dos primos médios -/

/-- `gV` em forma de linhas: `Σ_{k | N} h(k)·μ(N/k)`. -/
theorem gV_linha (h : ℕ → ℝ) (N : ℕ) :
    gV h N = ∑ k ∈ N.divisors, h k * ((μ (N / k) : ℤ) : ℝ) := by
  unfold gV
  exact Nat.sum_divisorsAntidiagonal (fun a b => h a * ((μ b : ℤ) : ℝ))

/-- **Um toque médio inverte o sinal**: se `h` se anula a partir de `Y` e `p ≥ Y` é primo que não
divide `v`, então `gV h (p·v) = −gV h v`. -/
theorem gV_mul_primo {h : ℕ → ℝ} {Y : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    {p v : ℕ} (hp : p.Prime) (hpY : Y ≤ p) (hpv : ¬ p ∣ v) (hv : v ≠ 0) :
    gV h (p * v) = - gV h v := by
  rw [gV_linha, gV_linha]
  have hpv0 : p * v ≠ 0 := mul_ne_zero hp.ne_zero hv
  have hsub : v.divisors ⊆ (p * v).divisors :=
    Nat.divisors_subset_of_dvd hpv0 (dvd_mul_left v p)
  have hzero : ∀ k ∈ (p * v).divisors, k ∉ v.divisors →
      h k * ((μ (p * v / k) : ℤ) : ℝ) = 0 := by
    intro k hk hkn
    have hk1 : k ∣ p * v := Nat.dvd_of_mem_divisors hk
    have hpk : p ∣ k := by
      by_contra hpk
      have hcop : Nat.Coprime k p :=
        Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk)
      exact hkn (Nat.mem_divisors.2 ⟨hcop.dvd_of_dvd_mul_left hk1, hv⟩)
    have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
    have hle : (p : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hkpos hpk
    rw [hY k (hpY.trans hle), zero_mul]
  rw [← Finset.sum_subset hsub hzero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkv : k ∣ v := Nat.dvd_of_mem_divisors hk
  have e : p * v / k = p * (v / k) := Nat.mul_div_assoc p hkv
  have hcop : Nat.Coprime p (v / k) :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hd => hpv (hd.trans (Nat.div_dvd_of_dvd hkv)))
  rw [e, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring

/-- **Extração**: para um conjunto `S` de primos `≥ Y` que não dividem `w`,
`gV h ((∏ S)·w) = (−1)^|S|·gV h w`. -/
theorem gV_extrai {h : ℕ → ℝ} {Y : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Y ≤ p) {w : ℕ} (hw : w ≠ 0) (hSw : ∀ p ∈ S, ¬ p ∣ w) :
    gV h ((∏ p ∈ S, p) * w) = (-1) ^ S.card * gV h w := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime ∧ Y ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hSw' : ∀ q ∈ S, ¬ q ∣ w := fun q hq => hSw q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS, mul_assoc]
    have hprod0 : (∏ q ∈ S, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hS' q hq).1.ne_zero
    have hndvd : ¬ p ∣ (∏ q ∈ S, q) * w := by
      intro hd
      rcases (Nat.Prime.dvd_mul hp.1).mp hd with h1 | h1
      · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.1.prime _).mp h1
        have : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 (hS' q hq).1).mp hpq
        exact hpS (this ▸ hq)
      · exact hSw p (Finset.mem_insert_self p S) h1
    rw [gV_mul_primo hY hp.1 hp.2 hndvd (mul_ne_zero hprod0 hw), ih hS' hSw', pow_succ]
    ring

/-- Cota trivial do vazamento num ponto. -/
theorem abs_gV_le {h : ℕ → ℝ} {Y H : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ H) (N : ℕ) :
    |gV h N| ≤ H * ((N.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) := by
  rw [gV_linha]
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  calc |∑ k ∈ N.divisors, h k * ((μ (N / k) : ℤ) : ℝ)|
      ≤ ∑ k ∈ N.divisors, |h k * ((μ (N / k) : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ N.divisors, (if (k : ℝ) < Y then H else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        have hmu : |((μ (N / k) : ℤ) : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := N / k)
          exact_mod_cast this
        by_cases hk : (k : ℝ) < Y
        · rw [ite_eq_left hk]
          calc |h k| * |((μ (N / k) : ℤ) : ℝ)| ≤ H * 1 :=
                mul_le_mul (hH k) hmu (abs_nonneg _) hH0
            _ = H := mul_one H
        · rw [hY k (not_lt.mp hk)]
          simp [hk]
    _ = H * ((N.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ## 3. Bonferroni -/

theorem soma_alternada (n R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ((n + 1).choose r : ℝ)
      = (-1) ^ R * (n.choose R : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

theorem soma_powerset_alternada {α : Type*} [DecidableEq α] (U : Finset α) (R : ℕ) :
    ∑ T ∈ U.powerset with T.card ≤ R, (-1 : ℝ) ^ T.card
      = ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * (U.card.choose r : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (R + 1))
    (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrR : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have e : ((U.powerset.filter (fun T => T.card ≤ R)).filter (fun T => T.card = r))
      = Finset.powersetCard r U := by
    rw [Finset.powersetCard_eq_filter, Finset.filter_filter]
    refine Finset.filter_congr fun T _ => ?_
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hrR, h⟩
  rw [e, Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

/-- **Bonferroni**: `|1[U = ∅] − Σ_{T ⊆ U, |T| ≤ R} (−1)^|T|| ≤ #{T ⊆ U : |T| = R+1}`. -/
theorem bonferroni {α : Type*} [DecidableEq α] (U : Finset α) (R : ℕ) :
    |(if U = ∅ then (1 : ℝ) else 0) - ∑ T ∈ U.powerset with T.card ≤ R, (-1 : ℝ) ^ T.card|
      ≤ ((U.powerset.filter (fun T => T.card = R + 1)).card : ℝ) := by
  rw [soma_powerset_alternada, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
  rcases Nat.eq_zero_or_pos U.card with h0 | hpos
  · have hU : U = ∅ := Finset.card_eq_zero.mp h0
    rw [ite_eq_left hU, h0, Finset.sum_range_succ']
    simp
  · obtain ⟨n, hn⟩ : ∃ n, U.card = n + 1 := ⟨U.card - 1, by omega⟩
    have hU : U ≠ ∅ := fun h => by rw [h, Finset.card_empty] at hn; omega
    rw [ite_eq_right hU, hn, soma_alternada, Nat.choose_succ_succ]
    push_cast
    rw [zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have : (0 : ℝ) ≤ (n.choose (R + 1) : ℝ) := Nat.cast_nonneg _
    linarith

end CotaDoVazamento

#print axioms CotaDoVazamento.vaughan
#print axioms CotaDoVazamento.gV_extrai
#print axioms CotaDoVazamento.abs_gV_le
#print axioms CotaDoVazamento.bonferroni
