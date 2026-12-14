/-
# O tipo II dentro do bloco (A, 2A], uniforme no padrão   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES
  TIIU : a cota uniforme (no padrão típico H) do tipo II.

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `J0_lema`  : com J₀ = [−2, jmax] e Pmax^k < 2^{jmax+1}, a partição diádica η(aProd f / 2^j) se anula
                 para j ∉ J₀.
  * `p2_termo` : a soma dos termos com p² ativo, cotada por 1/p ≤ 1/(p·Plow).
  * `TII_H`    : |Σ_{A<n≤2A} (b * Bc)(n)·g(n+2)·ψ_H(n+2)| ≤ TIIU para todo H típico.

HIPÓTESES
  * `hbil` : a cota bilinear de Lichtman no ponto x = A, para J = ativo k H (VazamentoBilinear.lean).
-/
import VazamentoTipoIBloco
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

theorem J0_lema {α : ℝ} {A : ℕ} {J : Finset ℕ} {Pmax : ℝ}
    (hPm : ∀ j ∈ J, ∀ p ∈ Pint α A j, (p : ℝ) ≤ Pmax)
    {η : ℝ → ℝ} (hη : ParticaoUnidade η) {jmax : ℤ} (hjmax : Pmax ^ J.card < 2 ^ (jmax + 1)) :
    ∀ f ∈ Afam α A J, ∀ j : ℤ, j ∉ Finset.Icc (-2 : ℤ) jmax → η ((aProd f : ℝ) / 2 ^ j) = 0 := by
  intro f hf j hj
  by_contra hne
  have h14 := hη.2.1 _ hne
  have hfj : ∀ i : J, f i ∈ Pint α A i := mem_Afam.mp hf
  have hprod1 : (1 : ℝ) ≤ aProd f := by
    have : 1 ≤ aProd f := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
      fun i _ => (prime_of_mem_Pint (hfj i)).ne_zero)
    exact_mod_cast this
  have hprodP : (aProd f : ℝ) ≤ Pmax ^ J.card := by
    unfold aProd
    push_cast
    calc ∏ i : J, (f i : ℝ) ≤ ∏ _i : J, Pmax :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hPm i i.2 (f i) (hfj i))
      _ = Pmax ^ J.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [Finset.mem_Icc] at hj
  by_cases hj2 : -2 ≤ j
  · have hjm : jmax < j := by
      by_contra hc; push Not at hc; exact hj ⟨hj2, hc⟩
    have h1 : (2 : ℝ) ^ (jmax + 1) ≤ 2 ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (aProd f : ℝ) / 2 ^ j < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith [h14.1]
  · push Not at hj2
    have h1 : (2 : ℝ) ^ j ≤ 2 ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
    have hpos : (0 : ℝ) < 2 ^ j := by positivity
    have h3 : (8 : ℝ) ≤ (aProd f : ℝ) / 2 ^ j := by
      rw [le_div_iff₀ hpos]
      calc 8 * (2 : ℝ) ^ j ≤ 8 * 2 ^ (-3 : ℤ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 1 := by rw [h2]; norm_num
        _ ≤ (aProd f : ℝ) := hprod1
    linarith [h14.2]

theorem p2_termo {P : Finset ℕ} {A : ℕ} (hA : 2 ≤ A) {Y Hm Plow Pmax s₀ : ℝ} (hHm : 0 ≤ Hm)
    (hPl : 0 < Plow) (hP : ∀ p ∈ P, Plow ≤ p ∧ 1 ≤ p) (hs : ∑ p ∈ P, (1 : ℝ) / p ≤ s₀)
    (hcard : (P.card : ℝ) ≤ Pmax) :
    2 * Hm * Real.log (2 * A) * ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
        (2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) + 2))
      ≤ 2 * Hm * Real.log (2 * A) * (8 * A * (1 + Real.log (2 * A)) * (s₀ / Plow) *
          (1 + Real.log ⌊Y⌋₊) + 4 * Real.sqrt (2 * A) * Pmax * ⌊Y⌋₊) := by
  have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hL0 : 0 ≤ Real.log (2 * (A : ℝ)) := Real.log_nonneg (by linarith)
  have hsqA : Nat.sqrt (2 * A) ≤ A := by
    have h1 : Nat.sqrt (2 * A) ≤ Nat.sqrt (A ^ 2) := Nat.sqrt_le_sqrt (by nlinarith)
    rwa [Nat.sqrt_eq'] at h1
  have hU : ((Nat.sqrt (2 * A) : ℕ) : ℝ) ≤ Real.sqrt (2 * A) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * A)
    push_cast at this; exact this
  have hharm : ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (1 / (u : ℝ)) ≤ 1 + Real.log (2 * A) := by
    refine (harm_le _).trans ?_
    rcases Nat.eq_zero_or_pos (Nat.sqrt (2 * A)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have : Real.log (Nat.sqrt (2 * A) : ℝ) ≤ Real.log (2 * (A : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hpos) (by
          have : (Nat.sqrt (2 * A) : ℝ) ≤ A := by exact_mod_cast hsqA
          linarith)
      linarith
  have hY₁ : 0 ≤ 1 + Real.log ⌊Y⌋₊ := by have := log_nonneg_nat ⌊Y⌋₊; linarith
  -- termo (p, k)
  have hpk : ∀ p ∈ P, ∀ k ∈ Finset.Icc 1 ⌊Y⌋₊,
      2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) + 2)
        ≤ 8 * A * (1 + Real.log (2 * A)) * (1 / (p : ℝ) ^ 2) * (1 / (k : ℝ))
          + 4 * Real.sqrt (2 * A) := by
    intro p hp k hk
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).2
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hD : (0 : ℝ) < ((p ^ 2 * k : ℕ) : ℝ) := by push_cast; positivity
    have hu : ∀ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)),
        2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) + 2
          ≤ (4 * A / ((p ^ 2 * k : ℕ) : ℝ)) * (1 / (u : ℝ)) + 2 := by
      intro u hu
      have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (Finset.mem_Icc.mp hu).1
      have huA : (u : ℝ) ≤ A := by exact_mod_cast ((Finset.mem_Icc.mp hu).2.trans hsqA)
      have h1 : 1 ≤ (A : ℝ) / u := by rw [le_div_iff₀ (by linarith)]; linarith
      have h2 : 2 * ((A : ℝ) / u + 1) ≤ 4 * A * (1 / (u : ℝ)) := by
        have e : 4 * (A : ℝ) * (1 / u) = 4 * (A / u) := by ring
        rw [e]; linarith
      have h3 : 2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) ≤ 4 * A * (1 / (u : ℝ)) / (p ^ 2 * k : ℕ) :=
        div_le_div_of_nonneg_right h2 hD.le
      have e2 : 4 * A * (1 / (u : ℝ)) / ((p ^ 2 * k : ℕ) : ℝ)
          = (4 * A / ((p ^ 2 * k : ℕ) : ℝ)) * (1 / (u : ℝ)) := by ring
      linarith
    calc 2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) + 2)
        ≤ 2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)),
            ((4 * A / ((p ^ 2 * k : ℕ) : ℝ)) * (1 / (u : ℝ)) + 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu) (by norm_num)
      _ = 2 * ((4 * A / ((p ^ 2 * k : ℕ) : ℝ)) * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (1 / (u : ℝ))
            + 2 * (Nat.sqrt (2 * A) : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul]
          push_cast; ring
      _ ≤ 2 * ((4 * A / ((p ^ 2 * k : ℕ) : ℝ)) * (1 + Real.log (2 * A))
            + 2 * Real.sqrt (2 * A)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hharm (by positivity)
          · linarith
      _ = 8 * A * (1 + Real.log (2 * A)) * (1 / (p : ℝ) ^ 2) * (1 / (k : ℝ))
            + 4 * Real.sqrt (2 * A) := by
          push_cast
          field_simp
          ring
  have hp2 : ∀ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ (1 / (p : ℝ)) * (1 / Plow) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).2
    have hpl := (hP p hp).1
    rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]; exact mul_le_mul_of_nonneg_left hpl (by linarith)
  have hsum_p2 : ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ s₀ / Plow := by
    calc ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ ∑ p ∈ P, (1 / (p : ℝ)) * (1 / Plow) := Finset.sum_le_sum hp2
      _ = (∑ p ∈ P, (1 : ℝ) / p) * (1 / Plow) := by rw [Finset.sum_mul]
      _ ≤ s₀ * (1 / Plow) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = s₀ / Plow := by ring
  have hk_sum : ∀ p ∈ P, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
      (8 * A * (1 + Real.log (2 * A)) * (1 / (p : ℝ) ^ 2) * (1 / (k : ℝ)) + 4 * Real.sqrt (2 * A))
      ≤ 8 * A * (1 + Real.log (2 * A)) * (1 / (p : ℝ) ^ 2) * (1 + Real.log ⌊Y⌋₊)
        + 4 * Real.sqrt (2 * A) * ⌊Y⌋₊ := by
    intro p hp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (harm_le _) (by positivity)
    · apply le_of_eq; push_cast; ring
  calc 2 * Hm * Real.log (2 * A) * ∑ p ∈ P, ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
        (2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) + 2))
      ≤ 2 * Hm * Real.log (2 * A) * ∑ p ∈ P, (8 * A * (1 + Real.log (2 * A)) *
          (1 / (p : ℝ) ^ 2) * (1 + Real.log ⌊Y⌋₊) + 4 * Real.sqrt (2 * A) * ⌊Y⌋₊) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun p hp => ?_
        exact (Finset.sum_le_sum (hpk p hp)).trans (hk_sum p hp)
    _ = 2 * Hm * Real.log (2 * A) * (8 * A * (1 + Real.log (2 * A)) *
          (∑ p ∈ P, 1 / (p : ℝ) ^ 2) * (1 + Real.log ⌊Y⌋₊)
          + 4 * Real.sqrt (2 * A) * P.card * ⌊Y⌋₊) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have e : ∑ p ∈ P, 8 * (A : ℝ) * (1 + Real.log (2 * A)) * (1 / (p : ℝ) ^ 2) *
              (1 + Real.log ⌊Y⌋₊)
            = 8 * A * (1 + Real.log (2 * A)) * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) *
              (1 + Real.log ⌊Y⌋₊) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [e]; ring
    _ ≤ 2 * Hm * Real.log (2 * A) * (8 * A * (1 + Real.log (2 * A)) * (s₀ / Plow) *
          (1 + Real.log ⌊Y⌋₊) + 4 * Real.sqrt (2 * A) * Pmax * ⌊Y⌋₊) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ hY₁
          exact mul_le_mul_of_nonneg_left hsum_p2 (by positivity)
        · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left hcard (by positivity)

/-- A cota uniforme do tipo II num padrão típico. -/
noncomputable def TIIU (A P t₀ t₁ B J₀c : ℕ) (Y Hm K AH Plow Pmax : ℝ) : ℝ :=
  ((t₁ + 1 - t₀ : ℕ) : ℝ) * P * (2 * ((J₀c : ℝ) * Real.sqrt (5 * Hm ^ 2 *
      (1 + Real.log ⌊Y⌋₊) ^ 3 * K * (A : ℝ) ^ 2 * (Real.log A) ^ (-AH))))
  + Real.log (2 * A) * Hm * (24 * A * (1 + Real.log ⌊Y⌋₊) * ((t₁ + 1 - t₀ : ℕ) : ℝ) / P
      + 8 * ((1 + Real.log ⌊Y⌋₊) + ⌊Y⌋₊) * 2 ^ (t₁ + 1))
  + 2 * Hm * Real.log (2 * A) * (8 * A * (1 + Real.log (2 * A)) * (62 * (B : ℝ) / Plow) *
      (1 + Real.log ⌊Y⌋₊) + 4 * Real.sqrt (2 * A) * Pmax * ⌊Y⌋₊)

theorem p_maior_que_dois {α x : ℝ} {j p : ℕ} (hl : 1 ≤ lam α x j) (hp : p ∈ Pint α x j) :
    (2 : ℝ) < p := by
  have h2 := (mem_Pint.mp hp).2.1
  have e1 : Real.exp 1 ≤ Real.exp (lam α x j) := Real.exp_le_exp.mpr hl
  linarith [dois_lt_exp_um]

theorem TII_H {α β ζ : ℝ} {A : ℕ} (hA : 4 ≤ A) {W₀ P t₀ t₁ : ℕ} (hP : 1 ≤ P)
    (ht₀ : 2 ^ t₀ ≤ W₀) (ht₁ : 2 * A / W₀ < 2 ^ (t₁ + 1)) (ht : t₀ ≤ t₁) (hPt : P ≤ 2 ^ t₀)
    (hW₀ : 1 ≤ W₀)
    {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm)
    {k : ℕ} {H : Finset ℕ} (hHB : H ⊆ Finset.Icc 1 (nB α β A)) (hHt : tipico k H)
    {Plow Pmax : ℝ} (hPl : 0 < Plow) (hPm : 1 ≤ Pmax)
    (hlam : ∀ j ∈ Finset.Icc 1 (nB α β A), 1 ≤ lam α A j)
    (hPr : ∀ j ∈ Finset.Icc 1 (nB α β A), ∀ p ∈ Pint α A j, Y < p ∧ Plow ≤ p ∧ (p : ℝ) ≤ Pmax)
    {η : ℝ → ℝ} (hη : ParticaoUnidade η) {jmax : ℤ} (hjmax : Pmax ^ k < 2 ^ (jmax + 1))
    {K AH δ : ℝ} (hK : 0 ≤ K)
    (hbil : ∀ M N : ℝ, (A : ℝ) ^ δ ≤ M → (A : ℝ) ^ δ ≤ N → (A : ℝ) / 4 ≤ M * N →
      M * N ≤ 3 * A →
      ∀ u₁ v₁ u₂ v₂ : ℕ, (∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) →
      ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ (Real.log A) ^ (2 : ℝ)) →
      ∀ j : ℤ, ∑ q ∈ Finset.Icc 1 (⌊4 * M * N⌋₊ + 2),
          (SY α ζ A η (ativo k H) u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ K * (M * N) * 2 ^ j * (Real.log A) ^ (-AH))
    (hδM : (A : ℝ) ^ δ ≤ 2 ^ t₀) (hδN : (A : ℝ) ^ δ ≤ (A : ℝ) / 2 ^ (t₁ + 1))
    (hlog2 : Real.log (2 * A) ≤ (Real.log A) ^ (2 : ℝ)) :
    |∑ n ∈ Finset.Ioc A (2 * A), (bV (zz ζ A) W₀ * Bc (zz ζ A) W₀) n *
        (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))|
      ≤ TIIU A P t₀ t₁ (nB α β A) (Finset.Icc (-2 : ℤ) jmax).card Y Hm K AH Plow Pmax := by
  have hspec := ativo_spec hHt
  have hJY : ∀ j ∈ ativo k H, ∀ p ∈ Pint α A j, Y ≤ p := fun j hj p hp =>
    (hPr j (hHB (hspec.1 hj)) p hp).1.le
  have hJ₀ := J0_lema (J := ativo k H) (fun j hj p hp => (hPr j (hHB (hspec.1 hj)) p hp).2.2) hη
    (by rw [hspec.2.1]; exact hjmax)
  have hII := tipoII_padrao hA hP ht₀ ht₁ ht hPt hW₀ hY hH hHB hHt hJY hη _ hJ₀ hK hbil hδM hδN
    hlog2
  refine hII.trans ?_
  unfold TIIU
  apply add_le_add le_rfl
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hAr : (4 : ℝ) ≤ A := by exact_mod_cast hA
  have hsub : ativos α A (ativo k H) ⊆ (Finset.Icc 1 (nB α β A)).biUnion (Pint α A) := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨j, hHB (hspec.1 hj), hpj⟩
  have hmem : ∀ p ∈ ativos α A (ativo k H), ∃ j ∈ Finset.Icc 1 (nB α β A), p ∈ Pint α A j := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp (hsub hp)
    exact ⟨j, hj, hpj⟩
  have hP2 : ∀ p ∈ ativos α A (ativo k H), Plow ≤ p ∧ 1 ≤ p := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := hmem p hp
    exact ⟨(hPr j hj p hpj).2.1, (prime_of_mem_Pint hpj).one_lt.le⟩
  have hs : ∑ p ∈ ativos α A (ativo k H), (1 : ℝ) / p ≤ 62 * (nB α β A : ℝ) := by
    have h1 := soma_x_PS (by linarith : (1 : ℝ) ≤ A) (Finset.Icc 1 (nB α β A))
      (fun j hj => (Finset.mem_Icc.mp hj).1) hlam
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    calc ∑ p ∈ ativos α A (ativo k H), (1 : ℝ) / p
        ≤ ∑ p ∈ (Finset.Icc 1 (nB α β A)).biUnion (Pint α A), (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
      _ ≤ ∑ p ∈ (Finset.Icc 1 (nB α β A)).biUnion (Pint α A), |1 / ((p : ℝ) - 1)| := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
          have hp2 : (2 : ℝ) < p := p_maior_que_dois (hlam j hj) hpj
          rw [abs_of_nonneg (by apply div_nonneg <;> linarith)]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
      _ ≤ 62 * (nB α β A : ℝ) := h1
  have hcard : ((ativos α A (ativo k H)).card : ℝ) ≤ Pmax := by
    have hsub2 : ativos α A (ativo k H) ⊆ Finset.Icc 1 ⌊Pmax⌋₊ := by
      intro p hp
      obtain ⟨j, hj, hpj⟩ := hmem p hp
      exact Finset.mem_Icc.mpr ⟨(prime_of_mem_Pint hpj).one_lt.le,
        Nat.le_floor (hPr j hj p hpj).2.2⟩
    have h1 := Finset.card_le_card hsub2
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    calc ((ativos α A (ativo k H)).card : ℝ) ≤ ⌊Pmax⌋₊ := by exact_mod_cast h1
      _ ≤ Pmax := Nat.floor_le (by linarith)
  exact p2_termo (by omega) hHm hPl hP2 hs hcard

end CotaDoVazamento

#print axioms CotaDoVazamento.J0_lema
#print axioms CotaDoVazamento.p2_termo
#print axioms CotaDoVazamento.TII_H
