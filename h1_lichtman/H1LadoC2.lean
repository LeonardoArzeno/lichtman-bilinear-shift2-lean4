/-
# Os arcos maiores: o lado u de uma célula como polinômio por classes   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). O polinômio Cdc c da célula c é k_c·Cd(…) com
  |k_c| ≤ 1, a fase e(j·a(mn + 2)/q) dependendo só dos resíduos mod q; daí a cota trivial numa janela.

DEFINIÇÕES
  Gc, Amc, Anc = as três projeções da célula c;  Psi q j ρ = e((j/q)·ρ₁(ρ₂ρ₃ + 2)) (representantes).
  kc c = η((1 + ε)^{c₁})·e(2β·Y(1 + ε)^{c₁}).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `ee_periodo`   : A ≡ A' (mod q) ⟹ e((j/q)A) = e((j/q)A').
  * `fib_produto`  : fib c = Gc × (Amc × Anc).
  * `Cdc_eq_Cd`    : Cdc c t = kc c · Cd q Ψ Gc Amc Anc ν b t.
  * `janela_Cdc_triv` : ∫_{s}^{s+ℓ} |Cdc c|² ≤ q⁶·(#Gc)²·(ℓ + 4K(1 + log K))·Lc²·K(1 + log K)³.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1LadoD
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Periodicidade da fase -/

theorem ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have := Complex.exp_int_mul_two_pi_mul_I k
  rw [← this]; congr 1; push_cast; ring

theorem ee_periodo {q : ℕ} (hq : 0 < q) (j₀ : ℤ) {A A' : ℕ} (h : (A : ZMod q) = (A' : ZMod q)) :
    ee ((j₀ / q : ℝ) * A) = ee ((j₀ / q : ℝ) * A') := by
  have h' : ((A : ℤ) : ZMod q) = ((A' : ℤ) : ZMod q) := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (A : ℤ) (A' : ℤ) q).mp h'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk' : (A' : ℝ) = A + q * k := by
    have : ((A' : ℤ) : ℝ) - ((A : ℤ) : ℝ) = (q : ℝ) * k := by exact_mod_cast hk
    push_cast at this; linarith
  rw [hk', show (j₀ / q : ℝ) * (A + q * k) = (j₀ / q : ℝ) * A + ((j₀ * k : ℤ) : ℝ) by
    push_cast; field_simp, ee_add, ee_int, mul_one]

/-- A fase em função das classes (representantes `val`). -/
noncomputable def Psi (q : ℕ) (j₀ : ℤ) (ρ : ZMod q × ZMod q × ZMod q) : ℂ :=
  ee ((j₀ / q : ℝ) * ((ρ.1.val * (ρ.2.1.val * ρ.2.2.val + 2) : ℕ) : ℝ))

theorem norm_Psi_le (q : ℕ) (j₀ : ℤ) (ρ : ZMod q × ZMod q × ZMod q) : ‖Psi q j₀ ρ‖ ≤ 1 := by
  unfold Psi; rw [norm_ee]

theorem fase_Psi {q : ℕ} [NeZero q] (j₀ : ℤ) (a m n : ℕ) :
    ee ((j₀ / q : ℝ) * ((a : ℝ) * (((m * n : ℕ) : ℝ) + 2))) = Psi q j₀ (res3 q a m n) := by
  unfold Psi res3
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have e1 : (a : ℝ) * (((m * n : ℕ) : ℝ) + 2) = ((a * (m * n + 2) : ℕ) : ℝ) := by push_cast; ring
  rw [e1]
  apply ee_periodo hq j₀
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-! ## 2. A célula como produto -/

namespace Dados

variable (D : Dados)

noncomputable def Gc (ε : ℝ) (c : ℕ × ℕ × ℕ) : Finset (D.J → ℕ) :=
  D.Gs.filter (fun g => cel ε ((aProd g : ℝ) / D.Y) = c.1)

noncomputable def Amc (ε M : ℝ) (c : ℕ × ℕ × ℕ) : Finset ℕ :=
  (Ioc D.u₁ D.v₁).filter (fun m => cel ε ((m : ℝ) / M) = c.2.1)

noncomputable def Anc (ε N : ℝ) (c : ℕ × ℕ × ℕ) : Finset ℕ :=
  (Ioc D.u₂ D.v₂).filter (fun n => cel ε ((n : ℝ) / N) = c.2.2)

noncomputable def kc (ε β : ℝ) (c : ℕ × ℕ × ℕ) : ℂ :=
  (D.η ((1 + ε) ^ c.1) : ℂ) * ee (2 * β * (D.Y * (1 + ε) ^ c.1))

end Dados

theorem fib_produto (D : Dados) (ε M N : ℝ) (c : ℕ × ℕ × ℕ) :
    D.fib ε M N c = D.Gc ε c ×ˢ (D.Amc ε M c ×ˢ D.Anc ε N c) := by
  obtain ⟨c1, c2, c3⟩ := c
  ext ⟨g, m, n⟩
  unfold Dados.fib Dados.Gc Dados.Amc Dados.Anc Dados.caixa Dados.chave
  simp only [mem_filter, mem_product, Prod.mk.injEq]
  tauto

theorem norm_kc_le (D : Dados) (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1) (ε β : ℝ)
    (c : ℕ × ℕ × ℕ) : ‖D.kc ε β c‖ ≤ 1 := by
  unfold Dados.kc
  rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη0 _)]
  exact hη1 _

theorem Cdc_eq_Cd (D : Dados) {ε β M N : ℝ} {j₀ : ℤ} {q : ℕ} [NeZero q] (c : ℕ × ℕ × ℕ) (t : ℝ) :
    D.Cdc ε β M N j₀ q c t = D.kc ε β c *
      Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c)
        (fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ)) (fun n => ((D.b n : ℝ) : ℂ)) t := by
  unfold Dados.Cdc Cd
  rw [fib_produto, sum_product, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold Dados.Wuc Dados.kc Dados.uval
  simp only
  rw [fase_Psi j₀ (aProd g) m n, show aProd g * (m * n) = aProd g * m * n by ring]
  push_cast
  ring

/-! ## 3. A cota trivial numa janela -/

theorem Gres_sub {J : Finset ℕ} (q : ℕ) (G : Finset (J → ℕ)) (r : ZMod q) : Gres q G r ⊆ G :=
  filter_subset _ _

theorem norm_bpol_Gres_le {J : Finset ℕ} (q : ℕ) (G : Finset (J → ℕ)) (r : ZMod q) (t : ℝ) :
    ‖bpol (Gres q G r) t‖ ≤ G.card :=
  (norm_bpol_le _ t).trans (by exact_mod_cast card_le_card (Gres_sub q G r))

theorem norm_coefRes_le (q : ℕ) (c : ℕ → ℂ) (r : ZMod q) {A : ℝ} (hA0 : 0 ≤ A) (hc : ∀ n, ‖c n‖ ≤ A)
    (n : ℕ) : ‖coefRes q c r n‖ ≤ A := by
  unfold coefRes; split_ifs
  · exact hc n
  · rw [norm_zero]; exact hA0

/-- **Cota trivial do lado u numa janela.** -/
theorem janela_Cdc_triv (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) {ε β M N : ℝ} {j₀ : ℤ} {q : ℕ} [NeZero q] (c : ℕ × ℕ × ℕ)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K) (s ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∫ t in s..(s + ℓ), ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ (q : ℝ) ^ 3 * ((q : ℝ) ^ 3 * (((D.Gc ε c).card : ℝ) ^ 2 *
          ((ℓ + 4 * (K : ℝ) * (1 + Real.log K)) * (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))))) := by
  have hL : 0 ≤ Lc := le_trans (abs_nonneg _) (hb 0)
  set ν : ℕ → ℂ := fun m => ((nuZ (zz D.ζ D.x) m : ℝ) : ℂ) with hν
  set bb : ℕ → ℂ := fun n => ((D.b n : ℝ) : ℂ) with hbb
  have hG1 : ∀ g ∈ D.Gc ε c, 1 ≤ aProd g := fun g hg =>
    aProd_pos (Gs_sub D (filter_subset _ _ hg))
  have hAm1 : ∀ m ∈ D.Amc ε M c, 1 ≤ m := by
    intro m hm; have := (mem_filter.mp hm).1; rw [mem_Ioc] at this; omega
  have hAn1 : ∀ n ∈ D.Anc ε N c, 1 ≤ n := by
    intro n hn; have := (mem_filter.mp hn).1; rw [mem_Ioc] at this; omega
  -- |Cdc|² ≤ |Cd|²
  have hpt : ∀ t, ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖ ^ 2 := by
    intro t
    rw [Cdc_eq_Cd, norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc ‖D.kc ε β c‖ * ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖
        ≤ 1 * ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖ :=
          mul_le_mul_of_nonneg_right (norm_kc_le D hη0 hη1 ε β c) (norm_nonneg _)
      _ = _ := one_mul _
  have hCdc_c : Continuous (fun t => ‖D.Cdc ε β M N j₀ q c t‖ ^ 2) :=
    (cont_Cdc D ε β M N j₀ q c).norm.pow 2
  have hCd_c : Continuous (fun t => ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm ?_) 2
    unfold Cd
    exact continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun m _ =>
      continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_en _)
  have h1 : ∫ t in s..(s + ℓ), ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
      ≤ ∫ t in s..(s + ℓ), ‖Cd q (Psi q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb t‖ ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith) (hCdc_c.intervalIntegrable _ _)
      (hCd_c.intervalIntegrable _ _) (fun t _ => hpt t)
  have h2 := Cd_janela q (Psi q j₀) (norm_Psi_le q j₀) (D.Gc ε c) (D.Amc ε M c) (D.Anc ε N c) ν bb
    hG1 hAm1 hAn1 (show s ≤ s + ℓ by linarith)
  refine h1.trans (h2.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- cada classe
  have hprod : prodSet (D.Amc ε M c) (D.Anc ε N c) ⊆ Icc 1 K := by
    intro k hk
    unfold prodSet at hk
    rw [mem_image] at hk
    obtain ⟨⟨m, n⟩, hmn, rfl⟩ := hk
    rw [mem_product] at hmn
    apply hK (m, n)
    unfold Dados.caixa
    rw [mem_product]
    exact ⟨(mem_filter.mp hmn.1).1, (mem_filter.mp hmn.2).1⟩
  have hclasse : ∀ ρ : ZMod q × ZMod q × ZMod q,
      ∫ t in s..(s + ℓ), ‖bpol (Gres q (D.Gc ε c) ρ.1) t * dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t *
        dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2
      ≤ ((D.Gc ε c).card : ℝ) ^ 2 *
          ((ℓ + 4 * (K : ℝ) * (1 + Real.log K)) * (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
    intro ρ
    have hMNc : Continuous (fun t => ‖dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t *
        dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2) :=
      ((continuous_dpol _ _).mul (continuous_dpol _ _)).norm.pow 2
    have hBMNc : Continuous (fun t => ‖bpol (Gres q (D.Gc ε c) ρ.1) t * dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t *
        dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2) :=
      (((continuous_bpol _).mul (continuous_dpol _ _)).mul (continuous_dpol _ _)).norm.pow 2
    have hpt2 : ∀ t, ‖bpol (Gres q (D.Gc ε c) ρ.1) t * dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t *
        dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2
        ≤ ((D.Gc ε c).card : ℝ) ^ 2 * ‖dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t *
          dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2 := by
      intro t
      rw [mul_assoc, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_bpol_Gres_le q _ _ t) 2) (sq_nonneg _)
    have hMV := valor_medio_MN (coefRes q ν ρ.2.1) (coefRes q bb ρ.2.2) hAm1 hAn1
      (A := 1) (B := Lc) zero_le_one hL
      (fun m _ => norm_coefRes_le q ν ρ.2.1 zero_le_one
        (fun m => by rw [hν]; simp only; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_nuZ_le _ _) m)
      (fun n _ => norm_coefRes_le q bb ρ.2.2 hL
        (fun n => by rw [hbb]; simp only; rw [Complex.norm_real, Real.norm_eq_abs]; exact hb n) n)
      hK1 hprod (T := ℓ / 2) (by linarith) (s + ℓ / 2)
    rw [show s + ℓ / 2 - ℓ / 2 = s by ring, show s + ℓ / 2 + ℓ / 2 = s + ℓ by ring] at hMV
    calc ∫ t in s..(s + ℓ), ‖bpol (Gres q (D.Gc ε c) ρ.1) t * dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t *
          dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2
        ≤ ∫ t in s..(s + ℓ), ((D.Gc ε c).card : ℝ) ^ 2 * ‖dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t *
          dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith) (hBMNc.intervalIntegrable _ _)
            ((continuous_const.mul hMNc).intervalIntegrable _ _) (fun t _ => hpt2 t)
      _ = ((D.Gc ε c).card : ℝ) ^ 2 * ∫ t in s..(s + ℓ), ‖dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t *
          dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
      _ ≤ ((D.Gc ε c).card : ℝ) ^ 2 *
          ((2 * (ℓ / 2) + 4 * (K : ℝ) * (1 + Real.log K)) * ((1 * Lc) ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) :=
          mul_le_mul_of_nonneg_left hMV (by positivity)
      _ = _ := by ring
  calc ∑ ρ : ZMod q × ZMod q × ZMod q,
        ∫ t in s..(s + ℓ), ‖bpol (Gres q (D.Gc ε c) ρ.1) t * dpol (coefRes q ν ρ.2.1) (D.Amc ε M c) t *
          dpol (coefRes q bb ρ.2.2) (D.Anc ε N c) t‖ ^ 2
      ≤ ∑ _ρ : ZMod q × ZMod q × ZMod q, ((D.Gc ε c).card : ℝ) ^ 2 *
          ((ℓ + 4 * (K : ℝ) * (1 + Real.log K)) * (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) :=
        sum_le_sum fun ρ _ => hclasse ρ
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod, ZMod.card]
        push_cast; ring

end H1Lichtman

#print axioms H1Lichtman.ee_periodo
#print axioms H1Lichtman.Cdc_eq_Cd
#print axioms H1Lichtman.janela_Cdc_triv
