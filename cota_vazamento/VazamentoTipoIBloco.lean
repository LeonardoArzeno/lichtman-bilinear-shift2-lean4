/-
# O tipo I dentro do bloco (A, 2A]   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES
  TIprop A₂ B₂ K₂ : o enunciado de `TI_cota` com as constantes B₂, K₂ fixas.
  TIU             : a cota uniforme (em t ∈ [A, 2A] e no conjunto S ⊆ [1, B]) de uma soma de tipo I
                    com coeficiente de módulo ≤ 1.

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `TI_c`        : |Σ_{q ≤ Q₁} c(q) Σ_{A<n≤t, q | n} R_z(n/q)·XI_S(n)| ≤ C₁·TIU.
  * `expande_TI`  : Σ_n f(n)·g(n+2)·ψ_H(n+2) = Σ_{G ⊆ H} (−1)^{|G|} Σ_n f(n)·XI_{G ∪ ([1,B]∖H)}(n),
                    se f se anula nos pares.
  * `TI_S`        : |Σ (a * log R_z)·XI_S| + |Σ (a * Λ_≤ * R_z)·XI_S| ≤ (2 ln 2A + 3 ln W₀)·TIU.
  * `TI_H`        : o mesmo para g·ψ_H, com o fator 2^B.
-/
import VazamentoExcTotal
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- O enunciado de `TI_cota` com as constantes fixas. -/
def TIprop (A₂ B₂ K₂ : ℝ) : Prop :=
  ∀ {α x z Y Hm C₁ Qz : ℝ} {h : ℕ → ℝ} (S : Finset ℕ)
      (c : ℕ → ℝ) {Q₁ R A t : ℕ}, 0 ≤ z → (∀ k : ℕ, Y ≤ k → h k = 0) → (∀ k, |h k| ≤ Hm) →
      (∀ q, |c q| ≤ C₁) → (∀ p ∈ S.biUnion (Pint α x), 2 < p ∧ Y ≤ p) → A ≤ t → t ≤ 2 * A →
      (∀ q ∈ Finset.Icc 1 Q₁, ∀ T ∈ (Pz z).powerset.filter (fun T => T.card ≤ R),
        ∀ T' ∈ (S.biUnion (Pint α x)).powerset.filter (fun T => T.card ≤ R),
          ((2 * (q * ∏ p ∈ T, p) * ∏ p ∈ T', p : ℕ) : ℝ) ≤ Qz) →
      (∀ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k : ℝ) < Y → 2 ≤ ((t + 2 : ℕ) : ℝ) / k ∧
        Qz ≤ Real.sqrt (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ B₂) →
      |∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ n ∈ Finset.Ioc A t,
          (if q ∣ n then Rz z (n / q) * XI α x h S n else 0)|
        ≤ C₁ * Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
              ((∑ p ∈ Pz z, (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
            + 2 * ⌊Y⌋₊ * Q₁ * ((Pz z).card : ℝ) ^ (R + 1))
          + C₁ * Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
              Real.exp (∑ p ∈ Pz z, (1 : ℝ) / p) *
              ((∑ p ∈ S.biUnion (Pint α x), (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
            + 2 * ⌊Y⌋₊ * Q₁ * ((R + 1) * (((Pz z).card : ℝ) + 1) ^ R) *
              ((S.biUnion (Pint α x)).card : ℝ) ^ (R + 1))
          + Hm * C₁ * ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ => (k : ℝ) < Y),
              2 * (K₂ * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂)

theorem TI_cota' (hBV : BVMoebius) {A₂ : ℝ} (hA₂ : 0 < A₂) :
    ∃ B₂ K₂ : ℝ, 0 < B₂ ∧ 0 ≤ K₂ ∧ TIprop A₂ B₂ K₂ := TI_cota hBV hA₂

/-- A cota uniforme do tipo I (coeficiente de módulo ≤ 1). -/
noncomputable def TIU (A₂ K₂ : ℝ) (A Q₁ R : ℕ) (z Y Hm : ℝ) (PSall : Finset ℕ) : ℝ :=
  Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
          ((∑ p ∈ Pz z, (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
        + 2 * ⌊Y⌋₊ * Q₁ * ((Pz z).card : ℝ) ^ (R + 1))
  + Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
          Real.exp (∑ p ∈ Pz z, (1 : ℝ) / p) *
          ((∑ p ∈ PSall, (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
        + 2 * ⌊Y⌋₊ * Q₁ * ((R + 1) * (((Pz z).card : ℝ) + 1) ^ R) * (PSall.card : ℝ) ^ (R + 1))
  + Hm * (2 * K₂ * (2 * A + 2) * (1 + Real.log ⌊Y⌋₊) / (Real.log (A / Y)) ^ A₂)

/-- O termo principal, uniforme em `t ∈ [A, 2A]`. -/
theorem TI_unif {A₂ K₂ : ℝ} (hA₂ : 0 < A₂) (hK₂ : 0 ≤ K₂) {A t : ℕ} {Y : ℝ} (hY1 : 1 ≤ Y)
    (hAY : 2 * Y ≤ A) (hAt : A ≤ t) (htA : t ≤ 2 * A) :
    ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ => (k : ℝ) < Y),
        2 * (K₂ * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂)
      ≤ 2 * K₂ * (2 * A + 2) * (1 + Real.log ⌊Y⌋₊) / (Real.log (A / Y)) ^ A₂ := by
  have hY0 : 0 < Y := by linarith
  have hAY2 : 2 ≤ (A : ℝ) / Y := by rw [le_div_iff₀ hY0]; linarith
  have hlAY : 0 < Real.log ((A : ℝ) / Y) := Real.log_pos (by linarith)
  have hD : 0 < (Real.log ((A : ℝ) / Y)) ^ A₂ := Real.rpow_pos_of_pos hlAY _
  have hterm : ∀ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ => (k : ℝ) < Y),
      2 * (K₂ * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂)
        ≤ (2 * K₂ * (2 * A + 2) / (Real.log (A / Y)) ^ A₂) * (1 / (k : ℝ)) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk'.1).1
    have hkY : (k : ℝ) < Y := hk'.2
    have hk0 : (0 : ℝ) < k := by linarith
    have htr : (A : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by push_cast; exact_mod_cast (by omega : A ≤ t + 2)
    have htr2 : ((t + 2 : ℕ) : ℝ) ≤ 2 * A + 2 := by push_cast; exact_mod_cast (by omega : t + 2 ≤ 2 * A + 2)
    have h1 : (A : ℝ) / Y ≤ ((t + 2 : ℕ) : ℝ) / k := by
      calc (A : ℝ) / Y ≤ (A : ℝ) / k := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk0 hkY.le
        _ ≤ ((t + 2 : ℕ) : ℝ) / k := div_le_div_of_nonneg_right htr hk0.le
    have h2 : Real.log ((A : ℝ) / Y) ≤ Real.log (((t + 2 : ℕ) : ℝ) / k) :=
      Real.log_le_log (by linarith) h1
    have h3 : (Real.log ((A : ℝ) / Y)) ^ A₂ ≤ (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂ :=
      Real.rpow_le_rpow hlAY.le h2 hA₂.le
    have h4 : K₂ * (((t + 2 : ℕ) : ℝ) / k) ≤ K₂ * ((2 * A + 2) / k) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htr2 hk0.le) hK₂
    calc 2 * (K₂ * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂)
        ≤ 2 * (K₂ * ((2 * A + 2) / k) / (Real.log ((A : ℝ) / Y)) ^ A₂) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          calc K₂ * (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂
              ≤ K₂ * ((2 * A + 2) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ A₂ :=
                div_le_div_of_nonneg_right h4 (hD.le.trans h3)
            _ ≤ K₂ * ((2 * A + 2) / k) / (Real.log ((A : ℝ) / Y)) ^ A₂ :=
                div_le_div_of_nonneg_left (by positivity) hD h3
      _ = (2 * K₂ * (2 * A + 2) / (Real.log (A / Y)) ^ A₂) * (1 / (k : ℝ)) := by ring
  calc _ ≤ ∑ k ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun k : ℕ => (k : ℝ) < Y),
        (2 * K₂ * (2 * A + 2) / (Real.log (A / Y)) ^ A₂) * (1 / (k : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (2 * K₂ * (2 * A + 2) / (Real.log (A / Y)) ^ A₂) * (1 / (k : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro k _ _; positivity
    _ = (2 * K₂ * (2 * A + 2) / (Real.log (A / Y)) ^ A₂) * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (k : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * K₂ * (2 * A + 2) / (Real.log (A / Y)) ^ A₂) * (1 + Real.log ⌊Y⌋₊) :=
        mul_le_mul_of_nonneg_left (harm_le _) (by positivity)
    _ = _ := by ring

theorem TI_c {A₂ B₂ K₂ : ℝ} (hTI : TIprop A₂ B₂ K₂) (hA₂ : 0 < A₂) (hB₂ : 0 < B₂) (hK₂ : 0 ≤ K₂)
    {α : ℝ} {A Q₁ R B : ℕ} (hA : 2 ≤ A)
    {z Y Hm Pmax C₁ : ℝ} (hz : 1 ≤ z) {h : ℕ → ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ Hm) (hY1 : 1 ≤ Y) (hAY : 2 * Y ≤ A)
    (hP : ∀ j ∈ Finset.Icc 1 B, ∀ p ∈ Pint α A j, 2 < p ∧ Y ≤ p ∧ (p : ℝ) ≤ Pmax) (hPm : 1 ≤ Pmax)
    (hlev : 2 * (Q₁ : ℝ) * z ^ R * Pmax ^ R ≤ Real.sqrt (A / Y) / (Real.log (3 * A)) ^ B₂)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 B) (c : ℕ → ℝ) (hc : ∀ q, |c q| ≤ C₁)
    {t : ℕ} (hAt : A ≤ t) (htA : t ≤ 2 * A) :
    |∑ q ∈ Finset.Icc 1 Q₁, c q * ∑ n ∈ Finset.Ioc A t,
        (if q ∣ n then Rz z (n / q) * XI α A h S n else 0)|
      ≤ C₁ * TIU A₂ K₂ A Q₁ R z Y Hm ((Finset.Icc 1 B).biUnion (Pint α A)) := by
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hc 0)
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hsub : S.biUnion (Pint α A) ⊆ (Finset.Icc 1 B).biUnion (Pint α A) := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨j, hS hj, hpj⟩
  have hPS : ∀ p ∈ S.biUnion (Pint α A), 2 < p ∧ Y ≤ p := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    have := hP j (hS hj) p hpj
    exact ⟨this.1, this.2.1⟩
  have hMQ : ∀ q ∈ Finset.Icc 1 Q₁, ∀ T ∈ (Pz z).powerset.filter (fun T => T.card ≤ R),
      ∀ T' ∈ (S.biUnion (Pint α A)).powerset.filter (fun T => T.card ≤ R),
        ((2 * (q * ∏ p ∈ T, p) * ∏ p ∈ T', p : ℕ) : ℝ) ≤ 2 * (Q₁ : ℝ) * z ^ R * Pmax ^ R := by
    intro q hq T hT T' hT'
    have hq' : (q : ℝ) ≤ Q₁ := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hT1 := Finset.mem_filter.mp hT
    have hT2 := Finset.mem_filter.mp hT'
    have hprodT : ∏ p ∈ T, (p : ℝ) ≤ z ^ R := by
      calc ∏ p ∈ T, (p : ℝ) ≤ ∏ p ∈ T, z := by
            refine Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => ?_)
            have hpz := Finset.mem_filter.mp (Finset.mem_powerset.mp hT1.1 hp)
            have : p ≤ ⌊z⌋₊ := (Finset.mem_Icc.mp hpz.1).2
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
        _ = z ^ T.card := Finset.prod_const _
        _ ≤ z ^ R := pow_le_pow_right₀ hz hT1.2
    have hprodT' : ∏ p ∈ T', (p : ℝ) ≤ Pmax ^ R := by
      calc ∏ p ∈ T', (p : ℝ) ≤ ∏ p ∈ T', Pmax := by
            refine Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => ?_)
            have hpS := Finset.mem_powerset.mp hT2.1 hp
            obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hpS
            exact (hP j (hS hj) p hpj).2.2
        _ = Pmax ^ T'.card := Finset.prod_const _
        _ ≤ Pmax ^ R := pow_le_pow_right₀ hPm hT2.2
    push_cast
    have h0 : (0 : ℝ) ≤ ∏ p ∈ T, (p : ℝ) := Finset.prod_nonneg fun p _ => Nat.cast_nonneg p
    have h0' : (0 : ℝ) ≤ ∏ p ∈ T', (p : ℝ) := Finset.prod_nonneg fun p _ => Nat.cast_nonneg p
    have hz0 : (0 : ℝ) ≤ z ^ R := by positivity
    calc 2 * ((q : ℝ) * ∏ p ∈ T, (p : ℝ)) * ∏ p ∈ T', (p : ℝ)
        ≤ 2 * ((Q₁ : ℝ) * z ^ R) * Pmax ^ R := by
          apply mul_le_mul _ hprodT' h0' (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hq' hprodT h0 (Nat.cast_nonneg _)
      _ = 2 * (Q₁ : ℝ) * z ^ R * Pmax ^ R := by ring
  have hlev' : ∀ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k : ℝ) < Y → 2 ≤ ((t + 2 : ℕ) : ℝ) / k ∧
      2 * (Q₁ : ℝ) * z ^ R * Pmax ^ R
        ≤ Real.sqrt (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ B₂ := by
    intro k hk hkY
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk0 : (0 : ℝ) < k := by linarith
    have hY0 : 0 < Y := by linarith
    have htr : (A : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by push_cast; exact_mod_cast (by omega : A ≤ t + 2)
    have h1 : (A : ℝ) / Y ≤ ((t + 2 : ℕ) : ℝ) / k := by
      calc (A : ℝ) / Y ≤ (A : ℝ) / k := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk0 hkY.le
        _ ≤ ((t + 2 : ℕ) : ℝ) / k := div_le_div_of_nonneg_right htr hk0.le
    have hAY2 : 2 ≤ (A : ℝ) / Y := by rw [le_div_iff₀ hY0]; linarith
    have h2 : ((t + 2 : ℕ) : ℝ) / k ≤ 3 * A := by
      have : ((t + 2 : ℕ) : ℝ) ≤ 3 * A := by
        push_cast
        have : (t : ℝ) ≤ 2 * A := by exact_mod_cast htA
        linarith
      calc ((t + 2 : ℕ) : ℝ) / k ≤ ((t + 2 : ℕ) : ℝ) / 1 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) one_pos hk1
        _ ≤ 3 * A := by rw [div_one]; exact this
    refine ⟨by linarith, ?_⟩
    have hl0 : 0 < Real.log (((t + 2 : ℕ) : ℝ) / k) := Real.log_pos (by linarith)
    have hl1 : Real.log (((t + 2 : ℕ) : ℝ) / k) ≤ Real.log (3 * A) := Real.log_le_log (by linarith) h2
    have hD1 : 0 < (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ B₂ := Real.rpow_pos_of_pos hl0 _
    have hD2 : (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ B₂ ≤ (Real.log (3 * A)) ^ B₂ :=
      Real.rpow_le_rpow hl0.le hl1 hB₂.le
    have hs : Real.sqrt ((A : ℝ) / Y) ≤ Real.sqrt (((t + 2 : ℕ) : ℝ) / k) := Real.sqrt_le_sqrt h1
    calc 2 * (Q₁ : ℝ) * z ^ R * Pmax ^ R ≤ Real.sqrt (A / Y) / (Real.log (3 * A)) ^ B₂ := hlev
      _ ≤ Real.sqrt (((t + 2 : ℕ) : ℝ) / k) / (Real.log (3 * A)) ^ B₂ :=
          div_le_div_of_nonneg_right hs (hD1.le.trans hD2)
      _ ≤ Real.sqrt (((t + 2 : ℕ) : ℝ) / k) / (Real.log (((t + 2 : ℕ) : ℝ) / k)) ^ B₂ :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hD1 hD2
  have hmain := hTI S c (by linarith : (0 : ℝ) ≤ z) hY hH hc hPS hAt htA hMQ hlev'
  refine hmain.trans ?_
  -- monotonia em S e uniformidade em t
  have hY₁0 : 0 ≤ 1 + Real.log ⌊Y⌋₊ := by have := log_nonneg_nat ⌊Y⌋₊; linarith
  have hQ₁0 : 0 ≤ 1 + Real.log Q₁ := by have := log_nonneg_nat Q₁; linarith
  have hs1 : (∑ p ∈ S.biUnion (Pint α A), (1 : ℝ) / p) ^ (R + 1)
      ≤ (∑ p ∈ (Finset.Icc 1 B).biUnion (Pint α A), (1 : ℝ) / p) ^ (R + 1) := by
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
  have hs2 : ((S.biUnion (Pint α A)).card : ℝ) ^ (R + 1)
      ≤ (((Finset.Icc 1 B).biUnion (Pint α A)).card : ℝ) ^ (R + 1) := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast Finset.card_le_card hsub
  have hX2 : 4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
        Real.exp (∑ p ∈ Pz z, (1 : ℝ) / p) *
        ((∑ p ∈ S.biUnion (Pint α A), (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
      + 2 * ⌊Y⌋₊ * Q₁ * ((R + 1) * (((Pz z).card : ℝ) + 1) ^ R) *
        ((S.biUnion (Pint α A)).card : ℝ) ^ (R + 1)
      ≤ 4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
        Real.exp (∑ p ∈ Pz z, (1 : ℝ) / p) *
        ((∑ p ∈ (Finset.Icc 1 B).biUnion (Pint α A), (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
      + 2 * ⌊Y⌋₊ * Q₁ * ((R + 1) * (((Pz z).card : ℝ) + 1) ^ R) *
        (((Finset.Icc 1 B).biUnion (Pint α A)).card : ℝ) ^ (R + 1) := by
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right hs1 (by positivity)
    · exact mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hU := TI_unif hA₂ hK₂ hY1 hAY hAt htA
  have h1 := mul_le_mul_of_nonneg_left hX2 (mul_nonneg hC₁ hHm)
  have h2 := mul_le_mul_of_nonneg_left hU (mul_nonneg hHm hC₁)
  calc _ ≤ C₁ * Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
              ((∑ p ∈ Pz z, (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
            + 2 * ⌊Y⌋₊ * Q₁ * ((Pz z).card : ℝ) ^ (R + 1))
        + C₁ * Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
            Real.exp (∑ p ∈ Pz z, (1 : ℝ) / p) *
            ((∑ p ∈ (Finset.Icc 1 B).biUnion (Pint α A), (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
          + 2 * ⌊Y⌋₊ * Q₁ * ((R + 1) * (((Pz z).card : ℝ) + 1) ^ R) *
            (((Finset.Icc 1 B).biUnion (Pint α A)).card : ℝ) ^ (R + 1))
        + Hm * C₁ * (2 * K₂ * (2 * A + 2) * (1 + Real.log ⌊Y⌋₊) / (Real.log (A / Y)) ^ A₂) :=
        add_le_add (add_le_add le_rfl h1) h2
    _ = _ := by unfold TIU; ring

/-! ## Os coeficientes de Vaughan -/

theorem aV_zero_of_gt {z W : ℝ} {q : ℕ} (h : W < q) : aV z W q = 0 := by
  show (if (q : ℝ) ≤ W then nuZ z q else 0) = 0
  rw [ite_eq_right (not_le.mpr h)]

theorem abs_aV_le (z W : ℝ) (q : ℕ) : |aV z W q| ≤ 1 := by
  show |(if (q : ℝ) ≤ W then nuZ z q else 0)| ≤ 1
  split_ifs
  · exact abs_nuZ_le z q
  · simp

theorem abs_LamLe_le (z W : ℝ) (e : ℕ) : |LamLe z W e| ≤ Λ e := by
  show |(if (e : ℝ) ≤ W then LamZ z e else 0)| ≤ Λ e
  have hΛ : 0 ≤ Λ e := ArithmeticFunction.vonMangoldt_nonneg
  split_ifs
  · rw [LamZ_apply, abs_mul, abs_of_nonneg hΛ, abs_of_nonneg (Rz_nonneg z e)]
    calc Λ e * Rz z e ≤ Λ e * 1 := mul_le_mul_of_nonneg_left (Rz_le_one z e) hΛ
      _ = Λ e := mul_one _
  · simpa using hΛ

theorem abs_aVLamLe_le (z W : ℝ) (q : ℕ) : |(aV z W * LamLe z W) q| ≤ Real.log q := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ q.divisorsAntidiagonal, aV z W x.1 * LamLe z W x.2|
      ≤ ∑ x ∈ q.divisorsAntidiagonal, |aV z W x.1 * LamLe z W x.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ q.divisorsAntidiagonal, Λ x.2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        calc |aV z W x.1| * |LamLe z W x.2| ≤ 1 * Λ x.2 :=
              mul_le_mul (abs_aV_le z W x.1) (abs_LamLe_le z W x.2) (abs_nonneg _) zero_le_one
          _ = Λ x.2 := one_mul _
    _ = Real.log q := by
        rw [Nat.sum_divisorsAntidiagonal' (fun _ b => Λ b)]
        exact ArithmeticFunction.vonMangoldt_sum

theorem aVLamLe_zero {z : ℝ} {W : ℕ} {q : ℕ} (hq : W ^ 2 < q) : (aV z W * LamLe z W) q = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h1 : x.1 ≤ W
  · have h2 : W < x.2 := by
      by_contra h2
      push Not at h2
      have := Nat.mul_le_mul h1 h2
      rw [hx'] at this
      nlinarith
    have : LamLe z W x.2 = 0 := by
      show (if (x.2 : ℝ) ≤ (W : ℝ) then LamZ z x.2 else 0) = 0
      rw [ite_eq_right (by push Not; exact_mod_cast h2)]
    rw [this, mul_zero]
  · push Not at h1
    rw [aV_zero_of_gt (by exact_mod_cast h1), zero_mul]

theorem abs_aVLamLe_le' (z : ℝ) {W : ℕ} (hW : 1 ≤ W) (q : ℕ) :
    |(aV z W * LamLe z W) q| ≤ 2 * Real.log W := by
  by_cases hq : q ≤ W ^ 2
  · refine (abs_aVLamLe_le z W q).trans ?_
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      have := log_nonneg_nat W; linarith
    · have : Real.log q ≤ Real.log ((W ^ 2 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hq)
      rw [Nat.cast_pow, Real.log_pow] at this
      push_cast at this
      linarith
  · push Not at hq
    rw [aVLamLe_zero hq, abs_zero]
    have := log_nonneg_nat W; linarith

theorem abs_aV_log_le (z : ℝ) {W : ℕ} (hW : 1 ≤ W) (q : ℕ) :
    |aV z W q * Real.log q| ≤ Real.log W := by
  by_cases hq : q ≤ W
  · rw [abs_mul]
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero, abs_zero, mul_zero]; exact log_nonneg_nat W
    · have h1 := abs_aV_le z W q
      have h2 : Real.log q ≤ Real.log W := Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hq)
      have h3 : 0 ≤ Real.log q := log_nonneg_nat q
      rw [abs_of_nonneg h3]
      calc |aV z W q| * Real.log q ≤ 1 * Real.log W := mul_le_mul h1 h2 h3 zero_le_one
        _ = Real.log W := one_mul _
  · push Not at hq
    rw [aV_zero_of_gt (by exact_mod_cast hq), zero_mul, abs_zero]
    exact log_nonneg_nat W

theorem restr_Icc (f : ℕ → ℝ) {Q₀ Q₁ : ℕ} (hQ : Q₀ ≤ Q₁) (hf : ∀ q, Q₀ < q → f q = 0) :
    ∑ q ∈ Finset.Icc 1 Q₁, f q = ∑ q ∈ Finset.Icc 1 Q₀, f q := by
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hQ)
  intro q hq hq'
  apply hf
  by_contra h
  push Not at h
  exact hq' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, h⟩)

/-! ## As duas somas de tipo I para um crivo S -/

theorem TI_S {A₂ B₂ K₂ : ℝ} (hTI : TIprop A₂ B₂ K₂) (hA₂ : 0 < A₂) (hB₂ : 0 < B₂) (hK₂ : 0 ≤ K₂)
    {α : ℝ} {A W₀ R B : ℕ} (hA : 2 ≤ A) (hW₀ : 1 ≤ W₀) (hW₀A : W₀ ^ 2 ≤ 2 * A)
    {z Y Hm Pmax : ℝ} (hz : 1 ≤ z) {h : ℕ → ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ Hm) (hY1 : 1 ≤ Y) (hAY : 2 * Y ≤ A)
    (hP : ∀ j ∈ Finset.Icc 1 B, ∀ p ∈ Pint α A j, 2 < p ∧ Y ≤ p ∧ (p : ℝ) ≤ Pmax) (hPm : 1 ≤ Pmax)
    (hlev : 2 * ((W₀ ^ 2 : ℕ) : ℝ) * z ^ R * Pmax ^ R
      ≤ Real.sqrt (A / Y) / (Real.log (3 * A)) ^ B₂)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 B) :
    |∑ n ∈ Finset.Ioc A (2 * A), (aV z W₀ * LogZ z) n * XI α A h S n|
      + |∑ n ∈ Finset.Ioc A (2 * A), (aV z W₀ * LamLe z W₀ * Rz z) n * XI α A h S n|
      ≤ (2 * Real.log (2 * A) + 3 * Real.log W₀) *
          TIU A₂ K₂ A (W₀ ^ 2) R z Y Hm ((Finset.Icc 1 B).biUnion (Pint α A)) := by
  set U := TIU A₂ K₂ A (W₀ ^ 2) R z Y Hm ((Finset.Icc 1 B).biUnion (Pint α A)) with hUdef
  have hW₀W : W₀ ≤ W₀ ^ 2 := by nlinarith
  -- (1) a parte com log
  rw [conv_LogZ_soma (aV z W₀) z (XI α A h S) A (2 * A) (2 * A) le_rfl]
  set w : ℕ → ℝ := fun n => ∑ q ∈ Finset.Icc 1 (W₀ ^ 2),
    (if q ∣ n then aV z W₀ q * (Rz z (n / q) * XI α A h S n) else 0) with hw
  have e1 : ∀ n, ∑ q ∈ Finset.Icc 1 (2 * A),
      (if q ∣ n then aV z W₀ q * (Rz z (n / q) * XI α A h S n) else 0) = w n := by
    intro n
    simp only [hw]
    apply restr_Icc _ hW₀A
    intro q hq
    rw [aV_zero_of_gt (by exact_mod_cast (show W₀ < q by omega)), zero_mul]
    simp
  have e2 : ∑ q ∈ Finset.Icc 1 (2 * A), (aV z W₀ q * Real.log q) * ∑ n ∈ Finset.Ioc A (2 * A),
      (if q ∣ n then Rz z (n / q) * XI α A h S n else 0)
      = ∑ q ∈ Finset.Icc 1 (W₀ ^ 2), (aV z W₀ q * Real.log q) * ∑ n ∈ Finset.Ioc A (2 * A),
      (if q ∣ n then Rz z (n / q) * XI α A h S n else 0) := by
    apply restr_Icc _ hW₀A
    intro q hq
    rw [aV_zero_of_gt (by exact_mod_cast (show W₀ < q by omega))]
    ring
  rw [Finset.sum_congr rfl (fun n _ => by rw [e1 n]), e2]
  have hpart : ∀ t ∈ Finset.Icc A (2 * A), |∑ n ∈ Finset.Ioc A t, w n| ≤ 1 * U := by
    intro t ht
    have ht' := Finset.mem_Icc.mp ht
    have e3 : ∑ n ∈ Finset.Ioc A t, w n = ∑ q ∈ Finset.Icc 1 (W₀ ^ 2), aV z W₀ q *
        ∑ n ∈ Finset.Ioc A t, (if q ∣ n then Rz z (n / q) * XI α A h S n else 0) := by
      simp only [hw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [e3]
    exact TI_c hTI hA₂ hB₂ hK₂ hA hz hY hH hY1 hAY hP hPm hlev hS (aV z W₀) (abs_aV_le z W₀)
      ht'.1 ht'.2
  have habel := abel_log w (by omega : 1 ≤ A) (by omega : A ≤ 2 * A) hpart
  have hlog2A : Real.log ((2 * A : ℕ) : ℝ) = Real.log (2 * (A : ℝ)) := by push_cast; rfl
  rw [hlog2A] at habel
  have hsec := TI_c hTI hA₂ hB₂ hK₂ hA hz hY hH hY1 hAY hP hPm hlev hS
    (fun q => aV z W₀ q * Real.log q) (abs_aV_log_le z hW₀) (by omega : A ≤ 2 * A) (le_refl (2 * A))
  -- (2) a parte com Λ_≤
  rw [conv_Rz_soma (aV z W₀ * LamLe z W₀) z (XI α A h S) A (2 * A) (2 * A) le_rfl]
  have e4 : ∑ q ∈ Finset.Icc 1 (2 * A), (aV z W₀ * LamLe z W₀) q * ∑ n ∈ Finset.Ioc A (2 * A),
      (if q ∣ n then Rz z (n / q) * XI α A h S n else 0)
      = ∑ q ∈ Finset.Icc 1 (W₀ ^ 2), (aV z W₀ * LamLe z W₀) q * ∑ n ∈ Finset.Ioc A (2 * A),
      (if q ∣ n then Rz z (n / q) * XI α A h S n else 0) := by
    apply restr_Icc _ hW₀A
    intro q hq
    rw [aVLamLe_zero hq, zero_mul]
  rw [e4]
  have hthird := TI_c hTI hA₂ hB₂ hK₂ hA hz hY hH hY1 hAY hP hPm hlev hS
    (fun q => (aV z W₀ * LamLe z W₀) q) (abs_aVLamLe_le' z hW₀) (by omega : A ≤ 2 * A)
    (le_refl (2 * A))
  calc |∑ n ∈ Finset.Ioc A (2 * A), Real.log n * w n
        - ∑ q ∈ Finset.Icc 1 (W₀ ^ 2), (aV z W₀ q * Real.log q) * ∑ n ∈ Finset.Ioc A (2 * A),
          (if q ∣ n then Rz z (n / q) * XI α A h S n else 0)|
      + |∑ q ∈ Finset.Icc 1 (W₀ ^ 2), (aV z W₀ * LamLe z W₀) q * ∑ n ∈ Finset.Ioc A (2 * A),
          (if q ∣ n then Rz z (n / q) * XI α A h S n else 0)|
      ≤ (2 * Real.log (2 * A) * (1 * U) + Real.log W₀ * U) + 2 * Real.log W₀ * U := by
        apply add_le_add _ hthird
        exact (abs_sub _ _).trans (add_le_add habel hsec)
    _ = (2 * Real.log (2 * A) + 3 * Real.log W₀) * U := by ring

/-! ## Do padrão aos crivos -/

theorem expande_TI {α x : ℝ} {B : ℕ} {H : Finset ℕ} (hHB : H ⊆ Finset.Icc 1 B) (h : ℕ → ℝ)
    (f : ℕ → ℝ) (hf : ∀ n, 2 ∣ n → f n = 0) (I : Finset ℕ) :
    ∑ n ∈ I, f n * (gV h (n + 2) * padrao α x B H (n + 2))
      = ∑ G ∈ H.powerset, (-1 : ℝ) ^ G.card *
          ∑ n ∈ I, f n * XI α x h (G ∪ (Finset.Icc 1 B \ H)) n := by
  have hpt : ∀ n, f n * (gV h (n + 2) * padrao α x B H (n + 2))
      = ∑ G ∈ H.powerset, (-1 : ℝ) ^ G.card * (f n * XI α x h (G ∪ (Finset.Icc 1 B \ H)) n) := by
    intro n
    by_cases hn : 2 ∣ n
    · rw [hf n hn]; simp
    · have hodd : n % 2 = 1 := by omega
      unfold XI
      rw [padrao_expande hHB, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [ite_eq_left hodd]; ring
  rw [Finset.sum_congr rfl (fun n _ => hpt n), Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [Finset.mul_sum]

theorem TI_H {A₂ B₂ K₂ : ℝ} (hTI : TIprop A₂ B₂ K₂) (hA₂ : 0 < A₂) (hB₂ : 0 < B₂) (hK₂ : 0 ≤ K₂)
    {α : ℝ} {A W₀ R B : ℕ} (hA : 2 ≤ A) (hW₀ : 1 ≤ W₀) (hW₀A : W₀ ^ 2 ≤ 2 * A)
    {z Y Hm Pmax : ℝ} (hz : 2 ≤ z) {h : ℕ → ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ Hm) (hY1 : 1 ≤ Y) (hAY : 2 * Y ≤ A)
    (hP : ∀ j ∈ Finset.Icc 1 B, ∀ p ∈ Pint α A j, 2 < p ∧ Y ≤ p ∧ (p : ℝ) ≤ Pmax) (hPm : 1 ≤ Pmax)
    (hlev : 2 * ((W₀ ^ 2 : ℕ) : ℝ) * z ^ R * Pmax ^ R
      ≤ Real.sqrt (A / Y) / (Real.log (3 * A)) ^ B₂)
    {H : Finset ℕ} (hHB : H ⊆ Finset.Icc 1 B) :
    |∑ n ∈ Finset.Ioc A (2 * A), (aV z W₀ * LogZ z) n * (gV h (n + 2) * padrao α A B H (n + 2))|
      + |∑ n ∈ Finset.Ioc A (2 * A),
          (aV z W₀ * LamLe z W₀ * Rz z) n * (gV h (n + 2) * padrao α A B H (n + 2))|
      ≤ 2 ^ B * ((2 * Real.log (2 * A) + 3 * Real.log W₀) *
          TIU A₂ K₂ A (W₀ ^ 2) R z Y Hm ((Finset.Icc 1 B).biUnion (Pint α A))) := by
  set U := (2 * Real.log (2 * A) + 3 * Real.log W₀) *
    TIU A₂ K₂ A (W₀ ^ 2) R z Y Hm ((Finset.Icc 1 B).biUnion (Pint α A)) with hU
  have hS : ∀ G ∈ H.powerset, G ∪ (Finset.Icc 1 B \ H) ⊆ Finset.Icc 1 B := by
    intro G hG
    apply Finset.union_subset ((Finset.mem_powerset.mp hG).trans hHB) Finset.sdiff_subset
  have hTS : ∀ G ∈ H.powerset, _ := fun G hG =>
    TI_S hTI hA₂ hB₂ hK₂ hA hW₀ hW₀A (by linarith) hY hH hY1 hAY hP hPm hlev (hS G hG)
  have hU0 : 0 ≤ U := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (hTS ∅ (Finset.empty_mem_powerset H))
  rw [expande_TI hHB h _ (fun n hn => aV_LogZ_par hz hn),
    expande_TI hHB h _ (fun n hn => aVLe_Rz_par hz hn)]
  have hb : ∀ (F : Finset ℕ → ℝ), |∑ G ∈ H.powerset, (-1 : ℝ) ^ G.card * F G|
      ≤ ∑ G ∈ H.powerset, |F G| := by
    intro F
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun G _ => ?_))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc _ ≤ ∑ G ∈ H.powerset, |∑ n ∈ Finset.Ioc A (2 * A),
          (aV z W₀ * LogZ z) n * XI α A h (G ∪ (Finset.Icc 1 B \ H)) n|
        + ∑ G ∈ H.powerset, |∑ n ∈ Finset.Ioc A (2 * A),
          (aV z W₀ * LamLe z W₀ * Rz z) n * XI α A h (G ∪ (Finset.Icc 1 B \ H)) n| :=
        add_le_add (hb _) (hb _)
    _ = ∑ G ∈ H.powerset, (|∑ n ∈ Finset.Ioc A (2 * A),
          (aV z W₀ * LogZ z) n * XI α A h (G ∪ (Finset.Icc 1 B \ H)) n|
        + |∑ n ∈ Finset.Ioc A (2 * A),
          (aV z W₀ * LamLe z W₀ * Rz z) n * XI α A h (G ∪ (Finset.Icc 1 B \ H)) n|) :=
        (Finset.sum_add_distrib).symm
    _ ≤ ∑ G ∈ H.powerset, U := Finset.sum_le_sum hTS
    _ = 2 ^ H.card * U := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 ^ B * U := by
        apply mul_le_mul_of_nonneg_right _ hU0
        have : H.card ≤ B := by
          have := Finset.card_le_card hHB
          rw [Nat.card_Icc] at this; omega
        exact pow_le_pow_right₀ (by norm_num) this

end CotaDoVazamento

#print axioms CotaDoVazamento.TI_unif
#print axioms CotaDoVazamento.TI_c
#print axioms CotaDoVazamento.abs_aVLamLe_le'
#print axioms CotaDoVazamento.abs_aV_log_le
#print axioms CotaDoVazamento.TI_S
#print axioms CotaDoVazamento.TI_H
