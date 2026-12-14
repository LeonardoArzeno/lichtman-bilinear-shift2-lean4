/-
# Os restos dos dois Bonferroni do tipo I, em forma explícita   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO (sem hipótese)
  * `soma_tau_mult`   : Σ_{A<n≤t, D | n} τ_Y(n+2) ≤ 2(t/D)(1 + ln⌊Y⌋) + 2⌊Y⌋.
  * `soma_inv_T_le`   : Σ_{T ⊆ P, |T| ≤ R} 1/∏T ≤ exp(Σ_{p∈P} 1/p).
  * `resto1_le`       : o resto do Bonferroni em R_z (TI_bonf1), explícito.
  * `resto2_le`       : o resto do Bonferroni no crivo do padrão (TI_bonf2), explícito.
-/
import VazamentoExcepcional
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

theorem soma_tau_mult (Y : ℝ) {D : ℕ} (hD : 1 ≤ D) (A t : ℕ) :
    ∑ n ∈ Finset.Ioc A t, (if D ∣ n then tauY Y (n + 2) else 0)
      ≤ 2 * ((t / D : ℕ) : ℝ) * (1 + Real.log ⌊Y⌋₊) + 2 * ⌊Y⌋₊ := by
  rw [soma_multiplos_Ioc (fun n => tauY Y (n + 2)) hD]
  have h := soma_tauY_ap Y D (A / D) (t / D)
  have hle : ((t / D - A / D : ℕ) : ℝ) ≤ ((t / D : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have hY0 : 0 ≤ 1 + Real.log ⌊Y⌋₊ := by have := log_nonneg_nat ⌊Y⌋₊; linarith
  calc ∑ j ∈ Finset.Ioc (A / D) (t / D), tauY Y (D * j + 2)
      ≤ 2 * ((t / D - A / D : ℕ) : ℝ) * (1 + Real.log ⌊Y⌋₊) + 2 * ⌊Y⌋₊ := h
    _ ≤ 2 * ((t / D : ℕ) : ℝ) * (1 + Real.log ⌊Y⌋₊) + 2 * ⌊Y⌋₊ := by nlinarith

theorem soma_inv_T_le (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (R : ℕ) :
    ∑ T ∈ P.powerset with T.card ≤ R, (1 / ((∏ p ∈ T, p : ℕ) : ℝ))
      ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / p) := by
  have hx : ∀ T ∈ P.powerset, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) = ∏ p ∈ T, (1 / (p : ℝ)) := by
    intro T _; push_cast; rw [Finset.prod_div_distrib, Finset.prod_const_one]
  calc ∑ T ∈ P.powerset with T.card ≤ R, (1 / ((∏ p ∈ T, p : ℕ) : ℝ))
      ≤ ∑ T ∈ P.powerset, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun T _ _ => by positivity)
    _ = ∑ T ∈ P.powerset, ∏ p ∈ T, (1 / (p : ℝ)) := Finset.sum_congr rfl hx
    _ = ∏ p ∈ P, (1 + 1 / (p : ℝ)) := (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, Real.exp (1 / (p : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro p _; positivity
        · intro p _; have := Real.add_one_le_exp (1 / (p : ℝ)); linarith
    _ = Real.exp (∑ p ∈ P, (1 : ℝ) / p) := (Real.exp_sum _ _).symm

theorem soma_inv_Tcard_le (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (r : ℕ) :
    ∑ T ∈ P.powerset with T.card = r, (1 / ((∏ p ∈ T, p : ℕ) : ℝ))
      ≤ (∑ p ∈ P, (1 : ℝ) / p) ^ r / r.factorial := by
  rw [← Finset.powersetCard_eq_filter]
  have hx : ∀ T ∈ P.powersetCard r, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) = ∏ p ∈ T, (1 / (p : ℝ)) := by
    intro T _; push_cast; rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl hx]
  exact esymm_le (fun p => 1 / (p : ℝ)) (fun p => by positivity) P r

/-- O resto do primeiro Bonferroni. -/
theorem resto1_le {α x z : ℝ} {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ Hm) (S : Finset ℕ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (Q₁ R A t : ℕ) (htA : t ≤ 2 * A) :
    C₁ * ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card = R + 1,
        ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then |XI α x h S n| else 0)
      ≤ C₁ * Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
            ((∑ p ∈ Pz z, (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
          + 2 * ⌊Y⌋₊ * Q₁ * ((Pz z).card : ℝ) ^ (R + 1)) := by
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hPz1 : ∀ p ∈ Pz z, 1 ≤ p := fun p hp => (Finset.mem_filter.mp hp).2.one_lt.le
  have hY0 : 0 ≤ 1 + Real.log ⌊Y⌋₊ := by have := log_nonneg_nat ⌊Y⌋₊; linarith
  have hD1 : ∀ q ∈ Finset.Icc 1 Q₁, ∀ T ∈ (Pz z).powerset, 1 ≤ q * ∏ p ∈ T, p := by
    intro q hq T hT
    have := (Finset.mem_Icc.mp hq).1
    have h2 : 1 ≤ ∏ p ∈ T, p := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      fun p hp => by have := hPz1 p (Finset.mem_powerset.mp hT hp); omega)
    nlinarith
  have hterm : ∀ q ∈ Finset.Icc 1 Q₁, ∀ T ∈ (Pz z).powerset.filter (fun T => T.card = R + 1),
      ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then |XI α x h S n| else 0)
        ≤ Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ))
          + 2 * ⌊Y⌋₊) := by
    intro q hq T hT
    have hTP := (Finset.mem_filter.mp hT).1
    have hD := hD1 q hq T hTP
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    calc ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then |XI α x h S n| else 0)
        ≤ ∑ n ∈ Finset.Ioc A t, Hm * (if q * (∏ p ∈ T, p) ∣ n then tauY Y (n + 2) else 0) := by
          refine Finset.sum_le_sum fun n _ => ?_
          split_ifs
          · exact abs_XI_le hY hH S n
          · simp
      _ = Hm * ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then tauY Y (n + 2) else 0) := by
          rw [Finset.mul_sum]
      _ ≤ Hm * (2 * ((t / (q * ∏ p ∈ T, p) : ℕ) : ℝ) * (1 + Real.log ⌊Y⌋₊) + 2 * ⌊Y⌋₊) :=
          mul_le_mul_of_nonneg_left (soma_tau_mult Y hD A t) hHm
      _ ≤ Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ))
          + 2 * ⌊Y⌋₊) := by
          apply mul_le_mul_of_nonneg_left _ hHm
          apply add_le_add _ le_rfl
          have hDr : (0 : ℝ) < ((q * ∏ p ∈ T, p : ℕ) : ℝ) := by exact_mod_cast hD
          have h1 : ((t / (q * ∏ p ∈ T, p) : ℕ) : ℝ) ≤ (2 * A : ℝ) / ((q * ∏ p ∈ T, p : ℕ) : ℝ) := by
            calc ((t / (q * ∏ p ∈ T, p) : ℕ) : ℝ) ≤ (t : ℝ) / ((q * ∏ p ∈ T, p : ℕ) : ℝ) :=
                  Nat.cast_div_le
              _ ≤ (2 * A : ℝ) / ((q * ∏ p ∈ T, p : ℕ) : ℝ) := by
                  apply div_le_div_of_nonneg_right _ hDr.le
                  exact_mod_cast htA
          have e : (2 * A : ℝ) / ((q * ∏ p ∈ T, p : ℕ) : ℝ)
              = 2 * A * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
            push_cast; field_simp
          rw [e] at h1
          nlinarith
  have hcard : (((Pz z).powerset.filter (fun T => T.card = R + 1)).card : ℝ)
      ≤ ((Pz z).card : ℝ) ^ (R + 1) := by
    rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_pow _ _
  have hharm : ∑ q ∈ Finset.Icc 1 Q₁, (1 / (q : ℝ)) ≤ 1 + Real.log Q₁ := harm_le Q₁
  have hesym := soma_inv_Tcard_le (Pz z) hPz1 (R + 1)
  rw [mul_assoc C₁ Hm]
  apply mul_le_mul_of_nonneg_left _ hC₁
  calc ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card = R + 1,
        ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n then |XI α x h S n| else 0)
      ≤ ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card = R + 1,
          Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ))
            + 2 * ⌊Y⌋₊) := Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun T hT => hterm q hq T hT
    _ = Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (∑ q ∈ Finset.Icc 1 Q₁, (1 / (q : ℝ))) *
            (∑ T ∈ (Pz z).powerset with T.card = R + 1, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)))
          + 2 * ⌊Y⌋₊ * Q₁ * (((Pz z).powerset.filter (fun T => T.card = R + 1)).card : ℝ)) := by
        set c := 4 * (A : ℝ) * (1 + Real.log ⌊Y⌋₊)
        set d := 2 * (⌊Y⌋₊ : ℝ)
        calc ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card = R + 1,
              Hm * (c * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) + d)
            = ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card = R + 1,
                (Hm * c * ((1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ))) + Hm * d) :=
              Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun T _ => by ring
          _ = Hm * c * ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card = R + 1,
                ((1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)))
              + ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card = R + 1, Hm * d := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          _ = Hm * c * ((∑ q ∈ Finset.Icc 1 Q₁, (1 / (q : ℝ))) *
                (∑ T ∈ (Pz z).powerset with T.card = R + 1, (1 / ((∏ p ∈ T, p : ℕ) : ℝ))))
              + (Q₁ : ℝ) * ((((Pz z).powerset.filter (fun T => T.card = R + 1)).card : ℝ) * (Hm * d)) := by
              rw [Finset.sum_mul_sum, Finset.sum_const, Finset.sum_const, Nat.card_Icc,
                nsmul_eq_mul, nsmul_eq_mul]
              simp
          _ = _ := by ring
    _ ≤ Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
            ((∑ p ∈ Pz z, (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
          + 2 * ⌊Y⌋₊ * Q₁ * ((Pz z).card : ℝ) ^ (R + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hHm
        have hA0 : (0 : ℝ) ≤ 4 * A * (1 + Real.log ⌊Y⌋₊) := by positivity
        have hs0 : 0 ≤ ∑ T ∈ (Pz z).powerset with T.card = R + 1,
            (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
        have hq0 : 0 ≤ ∑ q ∈ Finset.Icc 1 Q₁, (1 / (q : ℝ)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        apply add_le_add
        · have := mul_le_mul hharm hesym hs0 (by have := log_nonneg_nat Q₁; linarith)
          calc 4 * A * (1 + Real.log ⌊Y⌋₊) * (∑ q ∈ Finset.Icc 1 Q₁, (1 / (q : ℝ))) *
                (∑ T ∈ (Pz z).powerset with T.card = R + 1, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)))
              = 4 * A * (1 + Real.log ⌊Y⌋₊) * ((∑ q ∈ Finset.Icc 1 Q₁, (1 / (q : ℝ))) *
                (∑ T ∈ (Pz z).powerset with T.card = R + 1, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)))) := by
                ring
            _ ≤ 4 * A * (1 + Real.log ⌊Y⌋₊) * ((1 + Real.log Q₁) *
                ((∑ p ∈ Pz z, (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)) :=
                mul_le_mul_of_nonneg_left this hA0
            _ = _ := by ring
        · have h0 : (0 : ℝ) ≤ 2 * ⌊Y⌋₊ * Q₁ := by positivity
          exact mul_le_mul_of_nonneg_left hcard h0

theorem card_T_le (P : Finset ℕ) (R : ℕ) :
    (((P.powerset.filter (fun T => T.card ≤ R)).card : ℕ) : ℝ) ≤ (R + 1) * ((P.card : ℝ) + 1) ^ R := by
  have h1 : (P.powerset.filter (fun T => T.card ≤ R)) =
      (Finset.range (R + 1)).biUnion (fun r => P.powersetCard r) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨T.card, by omega, h1, rfl⟩
    · rintro ⟨r, hr, h1, h2⟩; exact ⟨h1, by omega⟩
  rw [h1]
  calc (((Finset.range (R + 1)).biUnion (fun r => P.powersetCard r)).card : ℝ)
      ≤ ∑ r ∈ Finset.range (R + 1), ((P.powersetCard r).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range (R + 1), ((P.card : ℝ) + 1) ^ R := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.card_powersetCard]
        have hr' : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        calc ((P.card.choose r : ℕ) : ℝ) ≤ ((P.card ^ r : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_le_pow _ _
          _ = (P.card : ℝ) ^ r := by push_cast; rfl
          _ ≤ ((P.card : ℝ) + 1) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) r
          _ ≤ ((P.card : ℝ) + 1) ^ R := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card)]) hr'
    _ = (R + 1) * ((P.card : ℝ) + 1) ^ R := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem soma_tripla {ι κ ν : Type*} (I : Finset ι) (J : Finset κ) (K : Finset ν)
    (u : ι → ℝ) (v : κ → ℝ) (w : ν → ℝ) (c d : ℝ) :
    ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, (c * u i * v j * w k + d)
      = c * (∑ i ∈ I, u i) * (∑ j ∈ J, v j) * (∑ k ∈ K, w k)
        + d * I.card * J.card * K.card := by
  have h1 : ∀ i j, ∑ k ∈ K, (c * u i * v j * w k + d)
      = c * u i * v j * (∑ k ∈ K, w k) + d * K.card := by
    intro i j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∀ i, ∑ j ∈ J, (c * u i * v j * (∑ k ∈ K, w k) + d * K.card)
      = c * u i * (∑ j ∈ J, v j) * (∑ k ∈ K, w k) + d * J.card * K.card := by
    intro i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ i ∈ I, (c * u i * (∑ j ∈ J, v j) * (∑ k ∈ K, w k) + d * J.card * K.card)
      = c * (∑ i ∈ I, u i) * (∑ j ∈ J, v j) * (∑ k ∈ K, w k) + d * I.card * J.card * K.card := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j)),
    Finset.sum_congr rfl (fun i _ => h2 i), h3]

/-- O resto do segundo Bonferroni. -/
theorem resto2_le {α x z : ℝ} {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ Hm) (S : Finset ℕ) (hPS : ∀ p ∈ S.biUnion (Pint α x), p.Prime ∧ Y ≤ p)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (Q₁ R A t : ℕ) (htA : t ≤ 2 * A) :
    C₁ * ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card ≤ R,
        ∑ T' ∈ (S.biUnion (Pint α x)).powerset with T'.card = R + 1,
          ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
            |gV h (n + 2)| else 0)
      ≤ C₁ * Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log Q₁) *
            Real.exp (∑ p ∈ Pz z, (1 : ℝ) / p) *
            ((∑ p ∈ S.biUnion (Pint α x), (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)
          + 2 * ⌊Y⌋₊ * Q₁ * ((R + 1) * (((Pz z).card : ℝ) + 1) ^ R) *
            ((S.biUnion (Pint α x)).card : ℝ) ^ (R + 1)) := by
  set PS := S.biUnion (Pint α x)
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hPz1 : ∀ p ∈ Pz z, 1 ≤ p := fun p hp => (Finset.mem_filter.mp hp).2.one_lt.le
  have hPS1 : ∀ p ∈ PS, 1 ≤ p := fun p hp => (hPS p hp).1.one_lt.le
  have hY0 : 0 ≤ 1 + Real.log ⌊Y⌋₊ := by have := log_nonneg_nat ⌊Y⌋₊; linarith
  -- termo (q, T, T')
  have hterm : ∀ q ∈ Finset.Icc 1 Q₁, ∀ T ∈ (Pz z).powerset.filter (fun T => T.card ≤ R),
      ∀ T' ∈ PS.powerset.filter (fun T => T.card = R + 1),
      ∑ n ∈ Finset.Ioc A t, (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then
          |gV h (n + 2)| else 0)
        ≤ Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
            (1 / ((∏ p ∈ T', p : ℕ) : ℝ)) + 2 * ⌊Y⌋₊) := by
    intro q hq T hT T' hT'
    have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hT'P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hPT : 1 ≤ ∏ p ∈ T, p := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      fun p hp => by have := hPz1 p (hTP hp); omega)
    have hPT' : 1 ≤ ∏ p ∈ T', p := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      fun p hp => by have := hPS1 p (hT'P hp); omega)
    set D := q * ∏ p ∈ T, p with hDdef
    set E := ∏ p ∈ T', p with hEdef
    have hD : 1 ≤ D := by rw [hDdef]; nlinarith
    -- τ_Y·[E | N] ≤ Σ_k [kE | N]
    have hcopE : ∀ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k : ℝ) < Y → Nat.Coprime k E := by
      intro k hk hkY
      apply Nat.Coprime.prod_right
      intro p hp
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd (hPS p (hT'P hp)).1).mpr
      intro hd
      have := Nat.le_of_dvd (Finset.mem_Icc.mp hk).1 hd
      have : (p : ℝ) ≤ k := by exact_mod_cast this
      have := (hPS p (hT'P hp)).2
      linarith
    have hn : ∀ n ∈ Finset.Ioc A t,
        (if D ∣ n ∧ E ∣ n + 2 then |gV h (n + 2)| else 0)
          ≤ Hm * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (if D ∣ n ∧ k * E ∣ n + 2 then (1 : ℝ) else 0) := by
      intro n _
      by_cases hc : D ∣ n ∧ E ∣ n + 2
      · rw [ite_eq_left hc]
        refine (abs_gV_le hY hH (n + 2)).trans (mul_le_mul_of_nonneg_left ?_ hHm)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        apply Nat.cast_le.mpr
        apply Finset.card_le_card_of_injOn id
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_filter] at hk
          rw [Finset.mem_coe, Finset.mem_filter]
          have hk1 := Nat.mem_divisors.mp hk.1
          have hkI : k ∈ Finset.Icc 1 ⌊Y⌋₊ :=
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hk1.1 (by omega), Nat.le_floor hk.2.le⟩
          exact ⟨hkI, hc.1, (hcopE k hkI hk.2).mul_dvd_of_dvd_of_dvd hk1.1 hc.2⟩
        · intro a _ b _ hab; exact hab
      · rw [ite_eq_right hc]
        exact mul_nonneg hHm (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    calc ∑ n ∈ Finset.Ioc A t, (if D ∣ n ∧ E ∣ n + 2 then |gV h (n + 2)| else 0)
        ≤ ∑ n ∈ Finset.Ioc A t, Hm * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
            (if D ∣ n ∧ k * E ∣ n + 2 then (1 : ℝ) else 0) := Finset.sum_le_sum hn
      _ = Hm * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ n ∈ Finset.Ioc A t,
            (if D ∣ n then (if k * E ∣ n + 2 then (1 : ℝ) else 0) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
          by_cases h1 : D ∣ n
          · by_cases h2 : k * E ∣ n + 2
            · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
            · rw [ite_eq_right (fun h' => h2 h'.2), ite_eq_left h1, ite_eq_right h2]
          · rw [ite_eq_right (fun h' => h1 h'.1), ite_eq_right h1]
      _ ≤ Hm * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (4 * A * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
            (1 / ((∏ p ∈ T', p : ℕ) : ℝ)) * (1 / (k : ℝ)) + 2) := by
          apply mul_le_mul_of_nonneg_left _ hHm
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [soma_multiplos_Ioc (fun n => if k * E ∣ n + 2 then (1 : ℝ) else 0) hD,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hkE : 0 < k * E := by positivity
          have hc := card_dvd_mul_add_two_le (A / D) (t / D) (k * E) D hkE
          have hlen : ((t / D - A / D : ℕ) : ℝ) ≤ (2 * A : ℝ) / D := by
            calc ((t / D - A / D : ℕ) : ℝ) ≤ ((t / D : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
              _ ≤ (t : ℝ) / D := Nat.cast_div_le
              _ ≤ (2 * A : ℝ) / D := by
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  exact_mod_cast htA
          have hDr : (0 : ℝ) < D := by exact_mod_cast hD
          have hkEr : (0 : ℝ) < ((k * E : ℕ) : ℝ) := by exact_mod_cast hkE
          have e : 2 * ((2 * A : ℝ) / D) / ((k * E : ℕ) : ℝ)
              = 4 * A * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
                (1 / ((∏ p ∈ T', p : ℕ) : ℝ)) * (1 / (k : ℝ)) := by
            rw [hDdef, hEdef]; push_cast; field_simp; ring
          calc (((Finset.Ioc (A / D) (t / D)).filter (fun j => k * E ∣ D * j + 2)).card : ℝ)
              ≤ 2 * ((t / D - A / D : ℕ) : ℝ) / ((k * E : ℕ) : ℝ) + 2 := hc
            _ ≤ 2 * ((2 * A : ℝ) / D) / ((k * E : ℕ) : ℝ) + 2 := by
                have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num : (0:ℝ) ≤ 2)) hkEr.le
                linarith
            _ = _ := by rw [e]
      _ ≤ Hm * (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
            (1 / ((∏ p ∈ T', p : ℕ) : ℝ)) + 2 * ⌊Y⌋₊) := by
          apply mul_le_mul_of_nonneg_left _ hHm
          set c := 4 * A * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
            (1 / ((∏ p ∈ T', p : ℕ) : ℝ)) with hc
          have hc0 : 0 ≤ c := by positivity
          have hh := harm_le ⌊Y⌋₊
          calc ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (c * (1 / (k : ℝ)) + 2)
              = c * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (k : ℝ)) + 2 * ⌊Y⌋₊ := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
                  nsmul_eq_mul]
                push_cast; ring
            _ ≤ c * (1 + Real.log ⌊Y⌋₊) + 2 * ⌊Y⌋₊ := by
                linarith [mul_le_mul_of_nonneg_left hh hc0]
            _ = 4 * A * (1 + Real.log ⌊Y⌋₊) * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
                (1 / ((∏ p ∈ T', p : ℕ) : ℝ)) + 2 * ⌊Y⌋₊ := by rw [hc]; ring
  -- soma sobre q, T, T'
  set a := 4 * (A : ℝ) * (1 + Real.log ⌊Y⌋₊)
  set b := 2 * (⌊Y⌋₊ : ℝ)
  have hcardT' : (((PS.powerset.filter (fun T => T.card = R + 1)).card : ℕ) : ℝ)
      ≤ (PS.card : ℝ) ^ (R + 1) := by
    rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_pow _ _
  have hcardT := card_T_le (Pz z) R
  have hharm := harm_le Q₁
  have hT1 := soma_inv_T_le (Pz z) hPz1 R
  have hT2 := soma_inv_Tcard_le PS hPS1 (R + 1)
  have hS1 : 0 ≤ ∑ q ∈ Finset.Icc 1 Q₁, (1 / (q : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
  have hS2 : 0 ≤ ∑ T ∈ (Pz z).powerset with T.card ≤ R, (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hS3 : 0 ≤ ∑ T' ∈ PS.powerset with T'.card = R + 1, (1 / ((∏ p ∈ T', p : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  rw [mul_assoc C₁ Hm]
  apply mul_le_mul_of_nonneg_left _ hC₁
  calc ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card ≤ R,
        ∑ T' ∈ PS.powerset with T'.card = R + 1, ∑ n ∈ Finset.Ioc A t,
          (if q * (∏ p ∈ T, p) ∣ n ∧ (∏ p ∈ T', p) ∣ n + 2 then |gV h (n + 2)| else 0)
      ≤ ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card ≤ R,
          ∑ T' ∈ PS.powerset with T'.card = R + 1,
            Hm * (a * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
              (1 / ((∏ p ∈ T', p : ℕ) : ℝ)) + b) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun T' hT' =>
          hterm q hq T hT T' hT'
    _ = Hm * (a * ((∑ q ∈ Finset.Icc 1 Q₁, (1 / (q : ℝ))) *
            ((∑ T ∈ (Pz z).powerset with T.card ≤ R, (1 / ((∏ p ∈ T, p : ℕ) : ℝ))) *
              (∑ T' ∈ PS.powerset with T'.card = R + 1, (1 / ((∏ p ∈ T', p : ℕ) : ℝ)))))
          + b * ((Q₁ : ℝ) * ((((Pz z).powerset.filter (fun T => T.card ≤ R)).card : ℝ) *
              ((PS.powerset.filter (fun T => T.card = R + 1)).card : ℝ)))) := by
        have e := soma_tripla (Finset.Icc 1 Q₁) ((Pz z).powerset.filter (fun T => T.card ≤ R))
          (PS.powerset.filter (fun T => T.card = R + 1)) (fun q => 1 / (q : ℝ))
          (fun T => 1 / ((∏ p ∈ T, p : ℕ) : ℝ)) (fun T' => 1 / ((∏ p ∈ T', p : ℕ) : ℝ))
          (Hm * a) (Hm * b)
        rw [Nat.card_Icc] at e
        calc _ = ∑ q ∈ Finset.Icc 1 Q₁, ∑ T ∈ (Pz z).powerset with T.card ≤ R,
              ∑ T' ∈ PS.powerset with T'.card = R + 1,
                (Hm * a * (1 / (q : ℝ)) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) *
                  (1 / ((∏ p ∈ T', p : ℕ) : ℝ)) + Hm * b) :=
              Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun T _ =>
                Finset.sum_congr rfl fun T' _ => by ring
          _ = _ := by rw [e]; push_cast; ring
    _ ≤ Hm * (a * ((1 + Real.log Q₁) * (Real.exp (∑ p ∈ Pz z, (1 : ℝ) / p) *
            ((∑ p ∈ PS, (1 : ℝ) / p) ^ (R + 1) / (R + 1).factorial)))
          + b * ((Q₁ : ℝ) * (((R + 1) * (((Pz z).card : ℝ) + 1) ^ R) * (PS.card : ℝ) ^ (R + 1)))) := by
        apply mul_le_mul_of_nonneg_left _ hHm
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ ha0
          apply mul_le_mul hharm _ (mul_nonneg hS2 hS3) (by have := log_nonneg_nat Q₁; linarith)
          exact mul_le_mul hT1 hT2 hS3 (Real.exp_pos _).le
        · apply mul_le_mul_of_nonneg_left _ hb0
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact mul_le_mul hcardT hcardT' (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end CotaDoVazamento

#print axioms CotaDoVazamento.resto1_le
#print axioms CotaDoVazamento.resto2_le
