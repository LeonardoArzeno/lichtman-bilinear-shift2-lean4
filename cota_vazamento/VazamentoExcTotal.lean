/-
# A parte excepcional do bloco, somada   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `soma_x_PS` : Σ_{p ∈ PS} 1/(p−1) ≤ 62·#S  (Mertens explícito da PaperLib).
  * `exc_bv`    : a soma dos erros nas classes d·∏T' (d ímpar ≤ Y, T' primos médios) é ≤ a soma de
                  Bombieri–Vinogradov até ⌊Y⌋·Pmax^{R+1} (os módulos d·∏T' são distintos).
  * `exc_H`     : para um H com menos de 3k elementos, a soma Σ_{d ≤ Y} Σ_n [d | n+2] Λ(n)·crivo(n+2).
  * `exc_total` : |Σ_{A<n≤2A} Λ(n)·g(n+2)·excep(n+2)| ≤ Hm·(3k+1)(B+1)^{3k}·(⌊Y⌋ ln 2A
                  + 12A(ln⌊Y⌋+1)(e·2^{3k}/2^B + 4(62B)^{R+1}/(R+1)!) + 4·Ebv),
                  com Ebv uma cota da soma de Bombieri–Vinogradov para primos (PaperLib).
-/
import VazamentoDecomp
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

theorem log_dois_lt_um : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9; linarith

theorem soma_x_PS {α x : ℝ} (hx : 1 ≤ x) (S : Finset ℕ) (hS1 : ∀ j ∈ S, 1 ≤ j)
    (hlam : ∀ j ∈ S, 1 ≤ lam α x j) :
    ∑ p ∈ S.biUnion (Pint α x), |1 / ((p : ℝ) - 1)| ≤ 62 * S.card := by
  have hdisj : (S : Set ℕ).PairwiseDisjoint (Pint α x) := by
    intro i hi j hj hij
    exact Pint_disjoint hx (hS1 i hi) (hS1 j hj) hij
  rw [Finset.sum_biUnion hdisj]
  have hj : ∀ j ∈ S, ∑ p ∈ Pint α x j, |1 / ((p : ℝ) - 1)| ≤ 62 := by
    intro j hjS
    have hl := hlam j hjS
    have hlt := log_dois_lt_um
    have hlog2 : Real.log 2 ≤ lam α x j := by linarith
    have h1 := soma_inv_Pint_le hlog2
    have hl0 : 0 < lam α x j := by linarith
    have h2 : 30 / lam α x j ≤ 30 := by
      rw [div_le_iff₀ hl0]; nlinarith
    calc ∑ p ∈ Pint α x j, |1 / ((p : ℝ) - 1)| ≤ ∑ p ∈ Pint α x j, 2 * (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_Pint hp).two_le
          have hp0 : (0 : ℝ) < p := by linarith
          rw [abs_of_nonneg (by apply div_nonneg <;> linarith)]
          rw [div_le_iff₀ (by linarith)]
          have e : 2 * (1 / (p : ℝ)) * ((p : ℝ) - 1) = 2 - 2 / p := by
            field_simp
          have h2p : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one hp0]; exact hp2
          rw [e]; linarith
      _ = 2 * ∑ p ∈ Pint α x j, (1 : ℝ) / p := by rw [Finset.mul_sum]
      _ ≤ 2 * (Real.log 2 + 30 / lam α x j) := by linarith
      _ ≤ 62 := by linarith
  calc ∑ j ∈ S, ∑ p ∈ Pint α x j, |1 / ((p : ℝ) - 1)| ≤ ∑ j ∈ S, (62 : ℝ) := Finset.sum_le_sum hj
    _ = 62 * S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem exc_bv {PS : Finset ℕ} {Y Pmax : ℝ}
    (hPS : ∀ p ∈ PS, p.Prime ∧ 2 < p ∧ Y < p ∧ (p : ℝ) ≤ Pmax)
    (hPm : 1 ≤ Pmax) (R : ℕ) {A : ℕ} (hA : 1 ≤ A) :
    ∑ d ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Odd, ∑ T' ∈ PS.powerset with T'.card ≤ R + 1,
        erroClasse (2 * (A : ℝ)) (d * ∏ p ∈ T', p)
      ≤ ∑ q ∈ Finset.Icc 1 ⌊(⌊Y⌋₊ : ℝ) * Pmax ^ (R + 1)⌋₊,
          Chebyshev.maxPsiModErrorInterval (2 * (A : ℝ)) q := by
  set D := (Finset.Icc 1 ⌊Y⌋₊).filter Odd with hDdef
  set TT := PS.powerset.filter (fun T' => T'.card ≤ R + 1) with hTTdef
  set f : ℕ × Finset ℕ → ℕ := fun i => i.1 * ∏ p ∈ i.2, p with hf
  have hDd : ∀ d ∈ D, 1 ≤ d ∧ (d : ℝ) ≤ ⌊Y⌋₊ ∧ (d : ℝ) < Y + 1 ∧ Odd d := by
    intro d hd
    have h1 := Finset.mem_filter.mp hd
    have h2 := Finset.mem_Icc.mp h1.1
    have hY1 : 1 ≤ ⌊Y⌋₊ := le_trans h2.1 h2.2
    have hYp : 0 ≤ Y := by
      have := Nat.floor_pos.mp (by omega : 0 < ⌊Y⌋₊); linarith
    have h3 : (d : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast h2.2
    have h4 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hYp
    exact ⟨h2.1, h3, by linarith, h1.2⟩
  have hTT : ∀ T' ∈ TT, T' ⊆ PS ∧ T'.card ≤ R + 1 := by
    intro T' hT'
    have := Finset.mem_filter.mp hT'
    exact ⟨Finset.mem_powerset.mp this.1, this.2⟩
  have hndvd : ∀ d ∈ D, ∀ p ∈ PS, ¬ p ∣ d := by
    intro d hd p hp hdvd
    have hd' := hDd d hd
    have := Nat.le_of_dvd (by omega) hdvd
    have hpd : (p : ℝ) ≤ d := by exact_mod_cast this
    have h1 := (hPS p hp).2.2.1
    have h2 : (d : ℝ) ≤ Y := hd'.2.1.trans (Nat.floor_le (by
      have := Nat.floor_pos.mp (by
        have := hd'.1
        have h3 : (1 : ℝ) ≤ ⌊Y⌋₊ := by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd'.1
          linarith [hd'.2.1]
        exact_mod_cast (show 0 < ⌊Y⌋₊ by exact_mod_cast (show (0 : ℝ) < ⌊Y⌋₊ by linarith)))
      linarith))
    linarith
  have key : ∀ d₁ ∈ D, ∀ d₂ ∈ D, ∀ T₁ ∈ TT, ∀ T₂ ∈ TT,
      d₁ * ∏ p ∈ T₁, p = d₂ * ∏ p ∈ T₂, p → T₁ ⊆ T₂ := by
    intro d₁ hd₁ d₂ hd₂ T₁ hT₁ T₂ hT₂ he p hp
    have hpP := hPS p ((hTT T₁ hT₁).1 hp)
    have hdvd : p ∣ d₂ * ∏ q ∈ T₂, q := by
      rw [← he]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
    rcases (Nat.Prime.dvd_mul hpP.1).mp hdvd with h | h
    · exact absurd h (hndvd d₂ hd₂ p ((hTT T₁ hT₁).1 hp))
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpP.1.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hpP.1 (hPS q ((hTT T₂ hT₂).1 hq)).1).mp hpq
      rw [this]; exact hq
  have hinj : Set.InjOn f ((D ×ˢ TT : Finset (ℕ × Finset ℕ)) : Set (ℕ × Finset ℕ)) := by
    rintro ⟨d₁, T₁⟩ h₁ ⟨d₂, T₂⟩ h₂ heq
    rw [Finset.coe_product] at h₁ h₂
    have h₁' := Set.mem_prod.mp h₁
    have h₂' := Set.mem_prod.mp h₂
    simp only [Finset.mem_coe] at h₁' h₂'
    simp only [hf] at heq
    have e1 : T₁ = T₂ := Finset.Subset.antisymm
      (key d₁ h₁'.1 d₂ h₂'.1 T₁ h₁'.2 T₂ h₂'.2 heq)
      (key d₂ h₂'.1 d₁ h₁'.1 T₂ h₂'.2 T₁ h₁'.2 heq.symm)
    have hprod : 0 < ∏ p ∈ T₂, p := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
      fun p hp => (hPS p ((hTT T₂ h₂'.2).1 hp)).1.ne_zero)
    rw [e1] at heq
    have e2 : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hprod heq
    rw [e1, e2]
  have hodd : ∀ i ∈ D ×ˢ TT, Odd (f i) := by
    intro i hi
    have hi' := Finset.mem_product.mp hi
    simp only [hf]
    apply Odd.mul (hDd i.1 hi'.1).2.2.2
    refine Finset.prod_induction (fun p => p) Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => ?_)
    have hpP := hPS p ((hTT i.2 hi'.2).1 hp)
    exact hpP.1.odd_of_ne_two (by omega)
  have hbound : ∀ i ∈ D ×ˢ TT, ((f i : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) * Pmax ^ (R + 1) := by
    intro i hi
    have hi' := Finset.mem_product.mp hi
    simp only [hf]
    push_cast
    have hT := hTT i.2 hi'.2
    have hprod : ∏ p ∈ i.2, (p : ℝ) ≤ Pmax ^ (R + 1) := by
      calc ∏ p ∈ i.2, (p : ℝ) ≤ ∏ p ∈ i.2, Pmax :=
            Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) (fun p hp => (hPS p (hT.1 hp)).2.2.2)
        _ = Pmax ^ i.2.card := Finset.prod_const _
        _ ≤ Pmax ^ (R + 1) := pow_le_pow_right₀ hPm hT.2
    exact mul_le_mul (hDd i.1 hi'.1).2.1 hprod (by positivity) (Nat.cast_nonneg _)
  have hA2 : (2 : ℝ) ≤ 2 * (A : ℝ) := by
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hsplit : ∑ d ∈ D, ∑ T' ∈ TT, erroClasse (2 * (A : ℝ)) (d * ∏ p ∈ T', p)
      = ∑ i ∈ D ×ˢ TT, erroClasse (2 * (A : ℝ)) (f i) := by
    rw [Finset.sum_product]
  rw [hsplit, ← Finset.sum_image (f := fun q => erroClasse (2 * (A : ℝ)) q) hinj]
  calc ∑ q ∈ (D ×ˢ TT).image f, erroClasse (2 * (A : ℝ)) q
      ≤ ∑ q ∈ (D ×ˢ TT).image f, Chebyshev.maxPsiModErrorInterval (2 * (A : ℝ)) q := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        exact erroClasse_le_max hA2 (hodd i hi).pos (hodd i hi)
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
          refine Finset.mem_Icc.mpr ⟨(hodd i hi).pos, Nat.le_floor (hbound i hi)⟩
        · intro q _ _
          exact Chebyshev.maxPsiModErrorInterval_nonneg _ _

theorem dois_lt_exp_um : (2 : ℝ) < Real.exp 1 := by
  have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith

theorem exc_H {α : ℝ} {A : ℕ} (hA : 2 ≤ A) {B k R : ℕ} {H : Finset ℕ} (hHB : H ⊆ Finset.Icc 1 B)
    (hHk : H.card < 3 * k) {Y Pmax Ebv : ℝ}
    (hlam : ∀ j ∈ Finset.Icc 1 B, 1 ≤ lam α A j)
    (h30 : ∀ j ∈ Finset.Icc 1 B, 30 * (B : ℝ) ≤ lam α A j)
    (hP : ∀ j ∈ Finset.Icc 1 B, ∀ p ∈ Pint α A j, Y < p ∧ (p : ℝ) ≤ Pmax) (hPm : 1 ≤ Pmax)
    (hR : 124 * (B : ℝ) ≤ R + 2)
    (hEbv : ∑ q ∈ Finset.Icc 1 ⌊(⌊Y⌋₊ : ℝ) * Pmax ^ (R + 1)⌋₊,
      Chebyshev.maxPsiModErrorInterval (2 * (A : ℝ)) q ≤ Ebv) :
    ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ n ∈ Finset.Ioc A (2 * A),
        (if d ∣ n + 2 then Λ n * crivo α A (Finset.Icc 1 B \ H) (n + 2) else 0)
      ≤ ⌊Y⌋₊ * Real.log (2 * A) + 12 * A * (Real.log ⌊Y⌋₊ + 1) *
          (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B + 4 * ((62 * B) ^ (R + 1) / (R + 1).factorial))
        + 4 * Ebv := by
  set S := Finset.Icc 1 B \ H with hSdef
  have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hS1 : ∀ j ∈ S, 1 ≤ j := fun j hj => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1
  have hSB : ∀ j ∈ S, j ∈ Finset.Icc 1 B := fun j hj => (Finset.mem_sdiff.mp hj).1
  have hcardS : S.card + H.card = B := by
    rw [hSdef, Finset.card_sdiff_add_card_eq_card hHB, Nat.card_Icc]; omega
  have hcard : (S.card : ℝ) ≤ B := by exact_mod_cast (show S.card ≤ B by omega)
  have hPSp : ∀ p ∈ S.biUnion (Pint α A), p.Prime ∧ 2 < p ∧ Y < p ∧ (p : ℝ) ≤ Pmax := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    have h1 := hP j (hSB j hj) p hpj
    have h2 := (mem_Pint.mp hpj).2.1
    have h3 : (2 : ℝ) < Real.exp (lam α A j) := by
      have := hlam j (hSB j hj)
      have e1 : Real.exp 1 ≤ Real.exp (lam α A j) := Real.exp_le_exp.mpr this
      linarith [dois_lt_exp_um]
    have h4 : (2 : ℝ) < p := by linarith
    exact ⟨prime_of_mem_Pint hpj, by exact_mod_cast h4, h1.1, h1.2⟩
  have hM₀0 : 0 ≤ Real.exp 1 * 2 ^ (3 * k) / 2 ^ B
      + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial) := by positivity
  -- a soma alternada truncada
  have halt : ∑ T' ∈ (S.biUnion (Pint α A)).powerset with T'.card ≤ R,
        (-1 : ℝ) ^ T'.card * ∏ p ∈ T', (1 / ((p : ℝ) - 1))
      + ∑ T' ∈ (S.biUnion (Pint α A)).powerset with T'.card = R + 1, ∏ p ∈ T', (1 / ((p : ℝ) - 1))
      ≤ Real.exp 1 * 2 ^ (3 * k) / 2 ^ B
        + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial) := by
    have hx0 : ∀ p : ℕ, 0 ≤ |1 / ((p : ℝ) - 1)| := fun p => abs_nonneg _
    have hxp : ∀ p ∈ S.biUnion (Pint α A), |1 / ((p : ℝ) - 1)| = 1 / ((p : ℝ) - 1) := by
      intro p hp
      have : (2 : ℝ) < p := by exact_mod_cast (hPSp p hp).2.1
      rw [abs_of_nonneg (by apply div_nonneg <;> linarith)]
    have hxe : ∀ T' ∈ (S.biUnion (Pint α A)).powerset,
        ∏ p ∈ T', (1 / ((p : ℝ) - 1)) = ∏ p ∈ T', |1 / ((p : ℝ) - 1)| := by
      intro T' hT'
      exact Finset.prod_congr rfl fun p hp => (hxp p (Finset.mem_powerset.mp hT' hp)).symm
    have hs : ∑ p ∈ S.biUnion (Pint α A), |1 / ((p : ℝ) - 1)| ≤ 62 * B := by
      have := soma_x_PS (by linarith : (1 : ℝ) ≤ A) S hS1 (fun j hj => hlam j (hSB j hj))
      linarith
    have hsR : ∑ p ∈ S.biUnion (Pint α A), |1 / ((p : ℝ) - 1)| ≤ ((R : ℝ) + 2) / 2 := by linarith
    have hal := alternada_le (fun p => |1 / ((p : ℝ) - 1)|) hx0 (S.biUnion (Pint α A)) R hsR
    have e1 : ∑ T' ∈ (S.biUnion (Pint α A)).powerset with T'.card ≤ R,
          (-1 : ℝ) ^ T'.card * ∏ p ∈ T', (1 / ((p : ℝ) - 1))
        = ∑ T' ∈ (S.biUnion (Pint α A)).powerset with T'.card ≤ R,
          (-1 : ℝ) ^ T'.card * ∏ p ∈ T', |1 / ((p : ℝ) - 1)| :=
      Finset.sum_congr rfl fun T' hT' => by rw [hxe T' (Finset.mem_filter.mp hT').1]
    have e2 : ∑ T' ∈ (S.biUnion (Pint α A)).powerset with T'.card = R + 1,
          ∏ p ∈ T', (1 / ((p : ℝ) - 1))
        = ∑ T' ∈ (S.biUnion (Pint α A)).powerset with T'.card = R + 1,
          ∏ p ∈ T', |1 / ((p : ℝ) - 1)| :=
      Finset.sum_congr rfl fun T' hT' => hxe T' (Finset.mem_filter.mp hT').1
    rw [e1, e2]
    refine hal.trans (add_le_add ?_ ?_)
    · have hprod : ∏ p ∈ S.biUnion (Pint α A), (1 - |1 / ((p : ℝ) - 1)|)
          = ∏ p ∈ S.biUnion (Pint α A), (1 - 1 / ((p : ℝ) - 1)) :=
        Finset.prod_congr rfl fun p hp => by rw [hxp p hp]
      rw [hprod]
      have hpl := prod_PS_le (by linarith : (1 : ℝ) ≤ A) S hS1
        (fun j hj => by have := hlam j (hSB j hj); linarith [log_dois_lt_um]) (α := α)
      refine hpl.trans ?_
      have hsum : ∑ j ∈ S, (Real.log 2 - 30 / lam α A j)
          = S.card * Real.log 2 - ∑ j ∈ S, 30 / lam α A j := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h30S : ∑ j ∈ S, 30 / lam α A j ≤ 1 := by
        rcases Nat.eq_zero_or_pos B with hB0 | hBpos
        · have : S = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro j hj
            have := Finset.mem_Icc.mp (hSB j hj)
            omega
          rw [this, Finset.sum_empty]; norm_num
        · have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hBpos
          have hj : ∀ j ∈ S, 30 / lam α A j ≤ 1 / B := by
            intro j hj
            have h1 := h30 j (hSB j hj)
            have hl0 : 0 < lam α A j := by linarith
            rw [div_le_div_iff₀ hl0 (by linarith)]
            linarith
          calc ∑ j ∈ S, 30 / lam α A j ≤ ∑ j ∈ S, 1 / (B : ℝ) := Finset.sum_le_sum hj
            _ = S.card / B := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hcard
      have hexp : Real.exp (-(∑ j ∈ S, (Real.log 2 - 30 / lam α A j)))
          ≤ Real.exp 1 / 2 ^ S.card := by
        rw [hsum]
        have e : Real.exp (1 - S.card * Real.log 2) = Real.exp 1 / 2 ^ S.card := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [← e]
        apply Real.exp_le_exp.mpr
        linarith
      refine hexp.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (2 : ℝ) ^ B ≤ 2 ^ S.card * 2 ^ (3 * k) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have he := Real.exp_pos 1
      have := mul_le_mul_of_nonneg_left h2 he.le
      linarith
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => hx0 p) hs _
  -- cota para cada d
  have hd_bound : ∀ d ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ n ∈ Finset.Ioc A (2 * A),
      (if d ∣ n + 2 then Λ n * crivo α A S (n + 2) else 0)
      ≤ Real.log (2 * A) + (A : ℝ) * ((d.totient : ℝ))⁻¹ * (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B
          + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial))
        + (if Odd d then 4 * ∑ T' ∈ (S.biUnion (Pint α A)).powerset with T'.card ≤ R + 1,
            erroClasse (2 * (A : ℝ)) (d * ∏ p ∈ T', p) else 0) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hL0 : 0 ≤ Real.log (2 * (A : ℝ)) := Real.log_nonneg (by linarith)
    have hφ : 0 ≤ (A : ℝ) * ((d.totient : ℝ))⁻¹ * (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B
          + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial)) := by positivity
    rcases Nat.even_or_odd d with hev | hodd
    · have h1 := exc_par (α := α) (x := (A : ℝ)) S (by omega : 1 ≤ A) hev
      have h2 : ¬ Odd d := Nat.not_odd_iff_even.mpr hev
      rw [ite_eq_right h2]
      linarith
    · rw [ite_eq_left hodd]
      have hdY : (d : ℝ) ≤ Y := by
        have h1 : (d : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast (Finset.mem_Icc.mp hd).2
        have h2 : 0 < ⌊Y⌋₊ := by have := (Finset.mem_Icc.mp hd).2; omega
        have h3 : (0 : ℝ) ≤ Y := by have := Nat.floor_pos.mp h2; linarith
        exact h1.trans (Nat.floor_le h3)
      have hkPS : ∀ p ∈ S.biUnion (Pint α A), ¬ p ∣ d := by
        intro p hp hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        have hpd : (p : ℝ) ≤ d := by exact_mod_cast this
        have := (hPSp p hp).2.2.1
        linarith
      have hcs := crivo_superior S (fun p hp => ⟨(hPSp p hp).1, (hPSp p hp).2.1⟩) hA hd1 hkPS R
      have hA0 : 0 ≤ (A : ℝ) / d.totient := by positivity
      have h3 := mul_le_mul_of_nonneg_left halt hA0
      have hsum4 : 2 * ∑ T' ∈ (S.biUnion (Pint α A)).powerset with T'.card ≤ R + 1,
            2 * erroClasse (2 * (A : ℝ)) (d * ∏ p ∈ T', p)
          = 4 * ∑ T' ∈ (S.biUnion (Pint α A)).powerset with T'.card ≤ R + 1,
            erroClasse (2 * (A : ℝ)) (d * ∏ p ∈ T', p) := by
        rw [← Finset.mul_sum]; ring
      have hdiv : (A : ℝ) / d.totient = (A : ℝ) * ((d.totient : ℝ))⁻¹ := div_eq_mul_inv _ _
      rw [hdiv] at h3 hcs
      linarith
  have hsum_d := Finset.sum_le_sum hd_bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul] at hsum_d
  have htot := Nat.sum_Icc_inv_totient_le ⌊Y⌋₊
  have hmid : ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (A : ℝ) * ((d.totient : ℝ))⁻¹ *
        (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial))
      ≤ 12 * A * (Real.log ⌊Y⌋₊ + 1) *
        (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial)) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_right _ hM₀0
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    nlinarith
  have hodd_sum : ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (if Odd d then 4 * ∑ T' ∈ (S.biUnion (Pint α A)).powerset
        with T'.card ≤ R + 1, erroClasse (2 * (A : ℝ)) (d * ∏ p ∈ T', p) else 0)
      ≤ 4 * Ebv := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have := exc_bv hPSp hPm R (by omega : 1 ≤ A)
    linarith
  have e3 : ((⌊Y⌋₊ + 1 - 1 : ℕ) : ℝ) = ⌊Y⌋₊ := by congr 1
  rw [e3] at hsum_d
  linarith

theorem exc_total {α : ℝ} {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ Hm) {A : ℕ} (hA : 2 ≤ A) {B k R : ℕ} {Pmax Ebv : ℝ}
    (hlam : ∀ j ∈ Finset.Icc 1 B, 1 ≤ lam α A j)
    (h30 : ∀ j ∈ Finset.Icc 1 B, 30 * (B : ℝ) ≤ lam α A j)
    (hP : ∀ j ∈ Finset.Icc 1 B, ∀ p ∈ Pint α A j, Y < p ∧ (p : ℝ) ≤ Pmax) (hPm : 1 ≤ Pmax)
    (hR : 124 * (B : ℝ) ≤ R + 2)
    (hEbv : ∑ q ∈ Finset.Icc 1 ⌊(⌊Y⌋₊ : ℝ) * Pmax ^ (R + 1)⌋₊,
      Chebyshev.maxPsiModErrorInterval (2 * (A : ℝ)) q ≤ Ebv) :
    |∑ n ∈ Finset.Ioc A (2 * A), Λ n * gV h (n + 2) * excep α A B k (n + 2)|
      ≤ Hm * ((3 * k + 1) * ((B : ℝ) + 1) ^ (3 * k)) *
          (⌊Y⌋₊ * Real.log (2 * A) + 12 * A * (Real.log ⌊Y⌋₊ + 1) *
            (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B + 4 * ((62 * B) ^ (R + 1) / (R + 1).factorial))
          + 4 * Ebv) := by
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hEbv0 : 0 ≤ Ebv := le_trans (Finset.sum_nonneg fun q _ =>
    Chebyshev.maxPsiModErrorInterval_nonneg _ _) hEbv
  have hX0 : 0 ≤ (⌊Y⌋₊ * Real.log (2 * A) + 12 * A * (Real.log ⌊Y⌋₊ + 1) *
            (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial))
          + 4 * Ebv) := by
    have h1 : 0 ≤ Real.log (2 * (A : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (⌊Y⌋₊ : ℝ) + 1 := by have := log_nonneg_nat ⌊Y⌋₊; linarith
    positivity
  have h1 : |∑ n ∈ Finset.Ioc A (2 * A), Λ n * gV h (n + 2) * excep α A B k (n + 2)|
      ≤ ∑ n ∈ Finset.Ioc A (2 * A), Λ n * |gV h (n + 2)| * excep α A B k (n + 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      abs_of_nonneg (excep_nonneg _ _ _ _ _)]
  have h2 := exc_reduz (α := α) (x := A) hY hH B k A
  have h3 : ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H, ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊,
        ∑ n ∈ Finset.Ioc A (2 * A),
          (if d ∣ n + 2 then Λ n * crivo α A (Finset.Icc 1 B \ H) (n + 2) else 0)
      ≤ ∑ H ∈ (Finset.Icc 1 B).powerset with ¬ tipico k H,
          (⌊Y⌋₊ * Real.log (2 * A) + 12 * A * (Real.log ⌊Y⌋₊ + 1) *
            (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial))
          + 4 * Ebv) := by
    refine Finset.sum_le_sum fun H hH' => ?_
    have hm := Finset.mem_filter.mp hH'
    exact exc_H hA (Finset.mem_powerset.mp hm.1) (card_nao_tipico hm.2) hlam h30 hP hPm hR hEbv
  have h4 : (((Finset.Icc 1 B).powerset.filter (fun H => ¬ tipico k H)).card : ℝ)
      ≤ (3 * k + 1) * ((B : ℝ) + 1) ^ (3 * k) := by
    have hsub : (Finset.Icc 1 B).powerset.filter (fun H => ¬ tipico k H)
        ⊆ (Finset.Icc 1 B).powerset.filter (fun H => H.card ≤ 3 * k) := by
      intro H hH'
      have hm := Finset.mem_filter.mp hH'
      exact Finset.mem_filter.mpr ⟨hm.1, (card_nao_tipico hm.2).le⟩
    have hc := card_T_le (Finset.Icc 1 B) (3 * k)
    rw [Nat.card_Icc] at hc
    have e : ((B + 1 - 1 : ℕ) : ℝ) = B := by congr 1
    rw [e] at hc
    push_cast at hc
    calc (((Finset.Icc 1 B).powerset.filter (fun H => ¬ tipico k H)).card : ℝ)
        ≤ (((Finset.Icc 1 B).powerset.filter (fun H => H.card ≤ 3 * k)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := hc
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  calc _ ≤ Hm * _ := h1.trans h2
    _ ≤ Hm * ((((Finset.Icc 1 B).powerset.filter (fun H => ¬ tipico k H)).card : ℝ) *
          (⌊Y⌋₊ * Real.log (2 * A) + 12 * A * (Real.log ⌊Y⌋₊ + 1) *
            (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial))
          + 4 * Ebv)) := mul_le_mul_of_nonneg_left h3 hHm
    _ ≤ Hm * (((3 * k + 1) * ((B : ℝ) + 1) ^ (3 * k)) *
          (⌊Y⌋₊ * Real.log (2 * A) + 12 * A * (Real.log ⌊Y⌋₊ + 1) *
            (Real.exp 1 * 2 ^ (3 * k) / 2 ^ B + 4 * ((62 * (B : ℝ)) ^ (R + 1) / (R + 1).factorial))
          + 4 * Ebv)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hX0) hHm
    _ = _ := by ring

end CotaDoVazamento

#print axioms CotaDoVazamento.soma_x_PS
#print axioms CotaDoVazamento.exc_bv
#print axioms CotaDoVazamento.exc_H
#print axioms CotaDoVazamento.exc_total
