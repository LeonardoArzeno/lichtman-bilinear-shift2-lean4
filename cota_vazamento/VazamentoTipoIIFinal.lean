/-
# A cota do tipo II do vazamento para um padrão típico   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `peca_cota`     : cota de uma peça fina (núcleo bilinear + sobra).
  * `TII_split`     : a soma de tipo II do padrão H é (−1)^k·(soma de Ramaré) + termos com p² ativo.
  * `tipoII_padrao` : |Σ_{A < n ≤ 2A} (b * Bc)(n)·gV h (n+2)·ψ_H(n+2)|
        ≤ nT·P·(caixa) + sobras + termos com p² ativo, com
        caixa = 2·#J₀·√(5H²(1 + ln⌊Y⌋)³·K·A²·(ln A)^{−AH}),
        sobras = ln(2A)·H·(24A(1 + ln⌊Y⌋)·nT/P + 8(1 + ln⌊Y⌋ + ⌊Y⌋)·2^{t₁+1}).

HIPÓTESES
  * `hbil` : a cota bilinear de Lichtman no ponto x = A (ver VazamentoBilinear.lean, BilinearLichtman).
-/
import VazamentoTipoIIGlobal
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

theorem peca_cota {α ζ : ℝ} {A : ℕ} (hA : 4 ≤ A) (W₀ : ℕ) {h : ℕ → ℝ} {Y Hm : ℝ}
    (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm)
    {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {phiM : ℕ → ℝ} (hphi1 : ∀ N, |phiM N| ≤ 1)
    {η : ℝ → ℝ} (hη : ParticaoUnidade η) (J₀ : Finset ℤ)
    (hJ₀ : ∀ f ∈ Afam α A J, ∀ j : ℤ, j ∉ J₀ → η ((aProd f : ℝ) / 2 ^ j) = 0)
    {K AH δ : ℝ} (hK : 0 ≤ K)
    (hbil : ∀ M N : ℝ, (A : ℝ) ^ δ ≤ M → (A : ℝ) ^ δ ≤ N → (A : ℝ) / 4 ≤ M * N →
      M * N ≤ 3 * A →
      ∀ u₁ v₁ u₂ v₂ : ℕ, (∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) →
      ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ (Real.log A) ^ (2 : ℝ)) →
      ∀ j : ℤ, ∑ q ∈ Finset.Icc 1 (⌊4 * M * N⌋₊ + 2),
          (SY α ζ A η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ K * (M * N) * 2 ^ j * (Real.log A) ^ (-AH))
    {P T s : ℕ} (hP : 1 ≤ P) (hPT : P ≤ 2 ^ T) (hs : s < P)
    (hδM : (A : ℝ) ^ δ ≤ 2 ^ T) (hδN : (A : ℝ) ^ δ ≤ (A : ℝ) / 2 ^ (T + 1))
    (hlog2 : Real.log (2 * A) ≤ (Real.log A) ^ (2 : ℝ)) :
    |∑ m ∈ Finset.Ioc (eT P T s) (eT P T (s + 1)), ∑ r ∈ Finset.Icc 1 (2 * A),
        (if A < m * r ∧ m * r ≤ 2 * A then
          bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r * somaRamare α A h J phiM (m * r + 2) else 0)|
      ≤ 2 * ((J₀.card : ℝ) * Real.sqrt (5 * Hm ^ 2 * (1 + Real.log ⌊Y⌋₊) ^ 3 * K *
            (A : ℝ) ^ 2 * (Real.log A) ^ (-AH)))
        + Real.log (2 * A) * Hm * (24 * A * (1 + Real.log ⌊Y⌋₊) / (P : ℝ) ^ 2
            + 8 * 2 ^ T * ((1 + Real.log ⌊Y⌋₊) + ⌊Y⌋₊) / P) := by
  set z := zz ζ A
  set a := eT P T s
  set a' := eT P T (s + 1)
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hAr : (4 : ℝ) ≤ A := by exact_mod_cast hA
  have hL2 : 0 ≤ Real.log (2 * (A : ℝ)) := Real.log_nonneg (by linarith)
  have hTa : 2 ^ T ≤ a := Nat.le_add_right _ _
  have haa : a ≤ a' := eT_mono P T (Nat.le_succ s)
  have ha' : a' ≤ 2 ^ (T + 1) := eT_le (Nat.succ_le_of_lt hs) hP
  have hda := eT_dif (s := s) hP hPT
  have ha1 : 1 ≤ a := le_trans Nat.one_le_two_pow hTa
  have hY₁0 : 0 ≤ 1 + Real.log ⌊Y⌋₊ := by have := log_nonneg_nat ⌊Y⌋₊; linarith
  have hYf0 : (0 : ℝ) ≤ ⌊Y⌋₊ := Nat.cast_nonneg _
  have hFb : ∀ m r, |bV z W₀ m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2)|
      ≤ |bV z W₀ m| * Bc z W₀ r * Hm * tauY Y (m * r + 2) := by
    intro m r
    rw [abs_mul, abs_mul, abs_of_nonneg (Bc_nonneg z W₀ r), mul_assoc _ Hm]
    exact mul_le_mul_of_nonneg_left
      (ramare_cota (by linarith) hY hH hJ1 hphi1 (by omega))
      (mul_nonneg (abs_nonneg _) (Bc_nonneg z W₀ r))
  have hsub := subdiv_peca (fun m r => bV z W₀ m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2))
    (fun m r => |bV z W₀ m| * Bc z W₀ r * Hm * tauY Y (m * r + 2)) hFb
    (a := a) (a' := a') (A := A) (B := 2 * A) ha1
  have hcore := peca_bilinear hA W₀ hY hH hphi1 hη J₀ hJ₀ hK hbil hTa haa ha' hδM hδN hlog2
  have hsob := sobra_peca z W₀ (Y := Y) hHm (A := A) ha1 haa
  have hsimp := sobra_simpl (A := A) hP hTa haa hda hL2 hHm hY₁0 hYf0
  set S₁ := ∑ m ∈ Finset.Ioc a a', ∑ r ∈ Finset.Icc 1 (2 * A),
      (if A < m * r ∧ m * r ≤ 2 * A then
        bV z W₀ m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2) else 0)
  set S₂ := ∑ m ∈ Finset.Ioc a a', ∑ r ∈ Finset.Ioc (A / a) (2 * A / a'),
      bV z W₀ m * Bc z W₀ r * somaRamare α A h J phiM (m * r + 2)
  calc |S₁| = |S₂ + (S₁ - S₂)| := by ring_nf
    _ ≤ |S₂| + |S₁ - S₂| := abs_add_le _ _
    _ ≤ _ := add_le_add hcore (hsub.trans (hsob.trans hsimp))

theorem TII_split {α β ζ : ℝ} {A : ℕ} (hA : 4 ≤ A) (W₀ : ℕ) {h : ℕ → ℝ} {Y Hm : ℝ}
    (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm)
    {k : ℕ} {H : Finset ℕ} (hHB : H ⊆ Finset.Icc 1 (nB α β A)) (hHt : tipico k H)
    (hJY : ∀ j ∈ ativo k H, ∀ p ∈ Pint α A j, Y ≤ p) :
    |∑ n ∈ Finset.Ioc A (2 * A), (bV (zz ζ A) W₀ * Bc (zz ζ A) W₀) n *
        (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))|
      ≤ |∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
          (if A < m * r ∧ m * r ≤ 2 * A then bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
            somaRamare α A h (ativo k H) (passivo α A (nB α β A) k H) (m * r + 2) else 0)|
        + 2 * Hm * Real.log (2 * A) * ∑ p ∈ ativos α A (ativo k H), ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
            (2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)),
              (2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) + 2)) := by
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hAr : (4 : ℝ) ≤ A := by exact_mod_cast hA
  have hx1 : (1 : ℝ) ≤ A := by linarith
  rw [conv_dupla]
  -- termo a termo: G = (−1)^k SR + (G − (−1)^k SR)
  have hterm : ∀ m r : ℕ,
      (if A < m * r ∧ m * r ≤ 2 * A then
        bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
          (gV h (m * r + 2) * padrao α A (nB α β A) H (m * r + 2)) else 0)
      = (-1) ^ k * (if A < m * r ∧ m * r ≤ 2 * A then bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
            somaRamare α A h (ativo k H) (passivo α A (nB α β A) k H) (m * r + 2) else 0)
        + (if A < m * r ∧ m * r ≤ 2 * A then bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
            (gV h (m * r + 2) * padrao α A (nB α β A) H (m * r + 2)
              - (-1) ^ k * somaRamare α A h (ativo k H) (passivo α A (nB α β A) k H)
                  (m * r + 2)) else 0) := by
    intro m r
    split_ifs <;> ring
  have hruim1 : ∀ m r : ℕ,
      |(if A < m * r ∧ m * r ≤ 2 * A then bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
            (gV h (m * r + 2) * padrao α A (nB α β A) H (m * r + 2)
              - (-1) ^ k * somaRamare α A h (ativo k H) (passivo α A (nB α β A) k H)
                  (m * r + 2)) else 0)|
      ≤ (if A < m * r ∧ m * r ≤ 2 * A then
          |bV (zz ζ A) W₀ m| * Bc (zz ζ A) W₀ r *
            (if ruim α A (ativo k H) (m * r + 2) then 2 * Hm * tauY Y (m * r + 2) else 0)
         else 0) := by
    intro m r
    by_cases hin : A < m * r ∧ m * r ≤ 2 * A
    · rw [ite_eq_left hin, ite_eq_left hin]
      rw [abs_mul, abs_mul, abs_of_nonneg (Bc_nonneg _ _ r)]
      have hv : m * r + 2 ≠ 0 := by omega
      have := troca_padrao (v := m * r + 2) hx1 hY hH hHB hHt hJY hv
      exact mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg _) (Bc_nonneg _ _ r))
    · rw [ite_eq_right hin, ite_eq_right hin, abs_zero]
  have hsum := ruins_le (zz ζ A) W₀ hHm hJY A
  have hL : ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
      (if A < m * r ∧ m * r ≤ 2 * A then
        bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
          (gV h (m * r + 2) * padrao α A (nB α β A) H (m * r + 2)) else 0)
      = (-1) ^ k * ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
          (if A < m * r ∧ m * r ≤ 2 * A then bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
            somaRamare α A h (ativo k H) (passivo α A (nB α β A) k H) (m * r + 2) else 0)
        + ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
          (if A < m * r ∧ m * r ≤ 2 * A then bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
            (gV h (m * r + 2) * padrao α A (nB α β A) H (m * r + 2)
              - (-1) ^ k * somaRamare α A h (ativo k H) (passivo α A (nB α β A) k H)
                  (m * r + 2)) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => hterm m r
  rw [hL]
  calc _ ≤ |(-1 : ℝ) ^ k * ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
          (if A < m * r ∧ m * r ≤ 2 * A then bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
            somaRamare α A h (ativo k H) (passivo α A (nB α β A) k H) (m * r + 2) else 0)|
        + |∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
          (if A < m * r ∧ m * r ≤ 2 * A then bV (zz ζ A) W₀ m * Bc (zz ζ A) W₀ r *
            (gV h (m * r + 2) * padrao α A (nB α β A) H (m * r + 2)
              - (-1) ^ k * somaRamare α A h (ativo k H) (passivo α A (nB α β A) k H)
                  (m * r + 2)) else 0)| := abs_add_le _ _
    _ ≤ _ := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        apply add_le_add le_rfl
        refine le_trans ?_ hsum
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => hruim1 m r)

theorem tipoII_padrao {α β ζ : ℝ} {A : ℕ} (hA : 4 ≤ A) {W₀ P t₀ t₁ : ℕ} (hP : 1 ≤ P)
    (ht₀ : 2 ^ t₀ ≤ W₀) (ht₁ : 2 * A / W₀ < 2 ^ (t₁ + 1)) (ht : t₀ ≤ t₁) (hPt : P ≤ 2 ^ t₀)
    (hW₀ : 1 ≤ W₀)
    {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm)
    {k : ℕ} {H : Finset ℕ} (hHB : H ⊆ Finset.Icc 1 (nB α β A)) (hHt : tipico k H)
    (hJY : ∀ j ∈ ativo k H, ∀ p ∈ Pint α A j, Y ≤ p)
    {η : ℝ → ℝ} (hη : ParticaoUnidade η) (J₀ : Finset ℤ)
    (hJ₀ : ∀ f ∈ Afam α A (ativo k H), ∀ j : ℤ, j ∉ J₀ → η ((aProd f : ℝ) / 2 ^ j) = 0)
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
      ≤ ((t₁ + 1 - t₀ : ℕ) : ℝ) * P * (2 * ((J₀.card : ℝ) * Real.sqrt (5 * Hm ^ 2 *
            (1 + Real.log ⌊Y⌋₊) ^ 3 * K * (A : ℝ) ^ 2 * (Real.log A) ^ (-AH))))
        + Real.log (2 * A) * Hm * (24 * A * (1 + Real.log ⌊Y⌋₊) * ((t₁ + 1 - t₀ : ℕ) : ℝ) / P
            + 8 * ((1 + Real.log ⌊Y⌋₊) + ⌊Y⌋₊) * 2 ^ (t₁ + 1))
        + 2 * Hm * Real.log (2 * A) * ∑ p ∈ ativos α A (ativo k H), ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊,
            (2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)),
              (2 * ((A : ℝ) / u + 1) / (p ^ 2 * k : ℕ) + 2)) := by
  set z := zz ζ A
  set J := ativo k H
  set B := nB α β A
  set SR := somaRamare α A h J (passivo α A B k H)
  have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hJ1 : ∀ j ∈ J, 1 ≤ j := fun j hj => (Finset.mem_Icc.mp (hHB ((ativo_spec hHt).1 hj))).1
  refine (TII_split hA W₀ hY hH hHB hHt hJY).trans (add_le_add ?_ le_rfl)
  set Φ : ℕ → ℝ := fun m => ∑ r ∈ Finset.Icc 1 (2 * A),
      (if A < m * r ∧ m * r ≤ 2 * A then bV z W₀ m * Bc z W₀ r * SR (m * r + 2) else 0) with hΦ
  have hΦ0 : ∀ m, m ≤ 2 ^ t₀ ∨ 2 ^ (t₁ + 1) ≤ m → Φ m = 0 := by
    intro m hm
    simp only [hΦ]
    refine Finset.sum_eq_zero fun r hr => ?_
    split_ifs with hin
    · rcases hm with hm | hm
      · have : bV z W₀ m = 0 := by
          rw [bV_apply, ite_eq_right]
          have : (m : ℝ) ≤ W₀ := by exact_mod_cast hm.trans ht₀
          linarith
        rw [this]; ring
      · have h1 : 2 * A < m * W₀ := by
          have h2 := lt_of_lt_of_le ht₁ hm
          rwa [Nat.div_lt_iff_lt_mul (by omega)] at h2
        have h2 : r < W₀ := by
          by_contra hr2
          push Not at hr2
          have := Nat.mul_le_mul_left m hr2
          omega
        have : Bc z W₀ r = 0 := Bc_zero z W₀ (by exact_mod_cast h2.le)
        rw [this]; ring
    · rfl
  have hbig : ∀ m, 2 * A < m → Φ m = 0 := by
    intro m hm
    simp only [hΦ]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 := (Finset.mem_Icc.mp hr).1
    have : ¬ (A < m * r ∧ m * r ≤ 2 * A) := by
      intro h'
      have : m ≤ m * r := by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ m * r := Nat.mul_le_mul_left m hr1
      omega
    rw [ite_eq_right this]
  show |∑ m ∈ Finset.Icc 1 (2 * A), Φ m| ≤ _
  rw [restringe_m Φ hΦ0 hbig, ladrilhos_m Φ hP ht]
  set nT := t₁ + 1 - t₀ with hnT
  set Box : ℝ := 2 * ((J₀.card : ℝ) * Real.sqrt (5 * Hm ^ 2 *
      (1 + Real.log ⌊Y⌋₊) ^ 3 * K * (A : ℝ) ^ 2 * (Real.log A) ^ (-AH))) with hBox
  set Y₁ : ℝ := 1 + Real.log ⌊Y⌋₊ with hY₁
  set Yf : ℝ := (⌊Y⌋₊ : ℝ) with hYf
  set L₂ := Real.log (2 * (A : ℝ)) with hL₂
  have hpeca : ∀ i ∈ Finset.range nT, ∀ s ∈ Finset.range P,
      |∑ m ∈ Finset.Ioc (eT P (t₀ + i) s) (eT P (t₀ + i) (s + 1)), Φ m|
        ≤ Box + L₂ * Hm * (24 * A * Y₁ / (P : ℝ) ^ 2 + 8 * 2 ^ (t₀ + i) * (Y₁ + Yf) / P) := by
    intro i hi s hs
    have hi' : i < nT := Finset.mem_range.mp hi
    have hs' : s < P := Finset.mem_range.mp hs
    have hPT : P ≤ 2 ^ (t₀ + i) := hPt.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hδMT : (A : ℝ) ^ δ ≤ 2 ^ (t₀ + i) := hδM.trans (by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show t₀ ≤ t₀ + i by omega))
    have hδNT : (A : ℝ) ^ δ ≤ (A : ℝ) / 2 ^ (t₀ + i + 1) := hδN.trans (by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show t₀ + i + 1 ≤ t₁ + 1 by omega))
    exact peca_cota hA W₀ hY hH hJ1 (passivo_abs_le B k H) hη J₀ hJ₀ hK hbil hP hPT hs'
      hδMT hδNT hlog2
  have hgeo := soma_geom t₀ nT
  have hnT' : t₀ + nT = t₁ + 1 := by omega
  rw [hnT'] at hgeo
  have hY₁0 : 0 ≤ Y₁ := by have := log_nonneg_nat ⌊Y⌋₊; linarith
  have hYf0 : 0 ≤ Yf := Nat.cast_nonneg _
  have hL₂0 : 0 ≤ L₂ := Real.log_nonneg (by
    have : (4 : ℝ) ≤ A := by exact_mod_cast hA
    linarith)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  calc |∑ i ∈ Finset.range nT, ∑ s ∈ Finset.range P,
        ∑ m ∈ Finset.Ioc (eT P (t₀ + i) s) (eT P (t₀ + i) (s + 1)), Φ m|
      ≤ ∑ i ∈ Finset.range nT, ∑ s ∈ Finset.range P,
          |∑ m ∈ Finset.Ioc (eT P (t₀ + i) s) (eT P (t₀ + i) (s + 1)), Φ m| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range nT, ∑ s ∈ Finset.range P,
          (Box + L₂ * Hm * (24 * A * Y₁ / (P : ℝ) ^ 2 + 8 * 2 ^ (t₀ + i) * (Y₁ + Yf) / P)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun s hs => hpeca i hi s hs
    _ = (nT : ℝ) * P * Box + L₂ * Hm * (24 * A * Y₁ * nT / P
          + 8 * (Y₁ + Yf) * ∑ i ∈ Finset.range nT, (2 : ℝ) ^ (t₀ + i)) := by
        have e1 : ∀ i ∈ Finset.range nT, ∑ s ∈ Finset.range P,
            (Box + L₂ * Hm * (24 * A * Y₁ / (P : ℝ) ^ 2 + 8 * 2 ^ (t₀ + i) * (Y₁ + Yf) / P))
            = ((P : ℝ) * Box + L₂ * Hm * (24 * A * Y₁ / P))
              + L₂ * Hm * (8 * (Y₁ + Yf)) * 2 ^ (t₀ + i) := by
          intro i _
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
          ring
        rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.mul_sum]
        field_simp
        ring
    _ ≤ (nT : ℝ) * P * Box + L₂ * Hm * (24 * A * Y₁ * nT / P + 8 * (Y₁ + Yf) * 2 ^ (t₁ + 1)) := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL₂0 hHm)
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = _ := by ring

end CotaDoVazamento

#print axioms CotaDoVazamento.peca_cota
#print axioms CotaDoVazamento.TII_split
#print axioms CotaDoVazamento.tipoII_padrao
