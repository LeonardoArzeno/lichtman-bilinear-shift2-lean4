/-
# Item (d): a média nas bases (Lichtman Prop. 10.2 para os caminhos)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue ate terminar" / "continua". Fecha o item (d) da etapa 1.3: a diferença
  entre os momentos com peso de nascimento verdadeiro [p | x] e médio 1/(p+1), somada nas bases,
  é limitada pela soma sobre os passeios relativos H de ‖C_H‖ vezes a cota de `media_passeio`.

DEFINIÇÕES
  cotaH C θ Dd N K H = K·(12E_H + 120π_H·A·B₀·larg(4608·N·D·Y)·(6/π²)/K)
                       + nRuins(famB ∘ t_H)·(30π_H·A·B₀·(6/π²)/K + 2E_H),
    A = D·Y·M, B₀ = N_y, E_H = C·A·B₀·(∏_{p ∈ psH} p)^5·min(A, B₀)^{−θ}, π_H = ∏_{p ∈ psH} 1/(p+1).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `telescopio`, `inclinacao` : x ∈ [A, 16A] e |det(v_e, v_{e+1})| ≤ c ⟹ |det(v_0, v_j)| ≤ 256·N·c.
  * `KwTZ_det` : aresta com núcleo não nulo ⟹ |det| ≤ 18·D·Y (suporte de ψ₁).
  * `CH_ne` : C_H ≠ 0 ⟹ w_0 = (1, 0) e todas as arestas não nulas.
  * `w2_cota` : C_H ≠ 0 e H realizado numa base ⟹ |w_{j,2}| ≤ 4608·N·D·Y.
  * `media_bases` : (Cor101 C θ, C ≥ 0, HipSup, N ≥ 1, Y > 0, D ≥ 0, D·Y·M ≥ 2, N_y ≥ 2, K ≥ 1)
        ‖Σ_{v₀ ∈ base} Σ_{f, g} (Ψ_verd − Ψ_medio)‖ ≤ Σ_{H ∈ HH} ‖C_H‖·cotaH(H).

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` (Lichtman Cor. 10.1; em H13Cor101 vem do Lema A.1 de Lü–Wang–Wu); `HipSup` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Cor. 10.1 e Prop. 10.2; (3.1) para os tamanhos.
-/
import H13Reindexa
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Inclinações: o determinante com a base num caminho de arestas curtas -/

/-- Telescópio: passos `≤ c` dão `|a j − a 0| ≤ j·c`. -/
theorem telescopio (a : ℕ → ℝ) {c : ℝ} {N : ℕ} (h : ∀ k < N, |a (k + 1) - a k| ≤ c) :
    ∀ j ≤ N, |a j - a 0| ≤ j * c := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := h k (by omega)
    calc |a (k + 1) - a 0| = |(a (k + 1) - a k) + (a k - a 0)| := by ring_nf
      _ ≤ |a (k + 1) - a k| + |a k - a 0| := abs_add_le _ _
      _ ≤ c + k * c := add_le_add h2 h1
      _ = ((k + 1 : ℕ) : ℝ) * c := by push_cast; ring

/-- **A cota das inclinações**: vetores com `x ∈ [A, 16A]` e determinantes consecutivos `≤ c`
têm `|det(v_0, v_j)| ≤ 256·N·c`. -/
theorem inclinacao {N : ℕ} {A c : ℝ} (hA : 0 < A) (v : Fin (N + 1) → ℕ × ℕ)
    (hx : ∀ j, A ≤ ((v j).1 : ℝ) ∧ ((v j).1 : ℝ) ≤ 16 * A)
    (hd : ∀ e : Fin N, |((detN (v e.castSucc) (v e.succ) : ℤ) : ℝ)| ≤ c) (j : Fin (N + 1)) :
    |((detN (v 0) (v j) : ℤ) : ℝ)| ≤ 256 * N * c := by
  have hc0 : 0 ≤ c ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact Or.inr h
    · exact Or.inl (le_trans (abs_nonneg _) (hd ⟨0, h⟩))
  set s : Fin (N + 1) → ℝ := fun j => ((v j).2 : ℝ) / (v j).1
  have hxpos : ∀ j, (0 : ℝ) < (v j).1 := fun j => lt_of_lt_of_le hA (hx j).1
  have hdet : ∀ i k, ((detN (v i) (v k) : ℤ) : ℝ) = ((v i).1 : ℝ) * (v k).1 * (s k - s i) := by
    intro i k
    unfold detN
    simp only [s]
    push_cast
    field_simp [(hxpos i).ne', (hxpos k).ne']
  set a : ℕ → ℝ := fun k => s ⟨min k N, by omega⟩
  have hstep : ∀ k < N, |a (k + 1) - a k| ≤ c / A ^ 2 := by
    intro k hk
    have e1 : a (k + 1) = s (⟨k, hk⟩ : Fin N).succ := by
      simp only [a]; congr 1; ext; simp; omega
    have e2 : a k = s (⟨k, hk⟩ : Fin N).castSucc := by
      simp only [a]; congr 1; ext; simp; omega
    rw [e1, e2]
    have h := hd ⟨k, hk⟩
    rw [hdet] at h
    set x1 := (((v (⟨k, hk⟩ : Fin N).castSucc).1 : ℕ) : ℝ)
    set x2 := (((v (⟨k, hk⟩ : Fin N).succ).1 : ℕ) : ℝ)
    have hx1 : A ≤ x1 := (hx _).1
    have hx2 : A ≤ x2 := (hx _).1
    have hAA : A ^ 2 ≤ x1 * x2 := by nlinarith
    rw [abs_mul, abs_of_pos (mul_pos (by linarith) (by linarith))] at h
    rw [le_div_iff₀ (by positivity)]
    have : A ^ 2 * |s (⟨k, hk⟩ : Fin N).succ - s (⟨k, hk⟩ : Fin N).castSucc| ≤
        x1 * x2 * |s (⟨k, hk⟩ : Fin N).succ - s (⟨k, hk⟩ : Fin N).castSucc| :=
      mul_le_mul_of_nonneg_right hAA (abs_nonneg _)
    linarith
  have ht := telescopio a hstep j.1 (by omega)
  have ea : a j.1 = s j := by simp only [a]; congr 1; ext; simp; omega
  have e0 : a 0 = s 0 := by simp only [a]; congr 1
  rw [ea, e0] at ht
  rw [hdet, abs_mul, abs_mul, abs_of_pos (hxpos 0), abs_of_pos (hxpos j)]
  have hjN : (j.1 : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.mp j.2)
  have hx0 := (hx 0).2
  have hxj := (hx j).2
  have hs : |s j - s 0| ≤ N * (c / A ^ 2) := by
    rcases hc0 with hc | hN
    · exact le_trans ht (mul_le_mul_of_nonneg_right hjN (by positivity))
    · have : j.1 = 0 := by have := j.2; omega
      have hj0 : j = 0 := Fin.ext this
      rw [hj0]; simp; rw [hN]; simp
  calc ((v 0).1 : ℝ) * (v j).1 * |s j - s 0| ≤ (16 * A) * (16 * A) * (N * (c / A ^ 2)) := by
        apply mul_le_mul (mul_le_mul hx0 hxj (by positivity) (by positivity)) hs (abs_nonneg _)
          (by positivity)
    _ = 256 * N * c := by field_simp; ring

namespace DadosOp

variable {O : DadosOp}

/-! ## 2. O que C_H ≠ 0 dá -/

/-- Uma aresta com núcleo não nulo tem determinante `|n| ≤ 18·D·Y`. -/
theorem KwTZ_det {Dd : ℝ} {t t' : O.J → Fin (O.nA + 1) → ℕ} {l : O.J → Fin (O.nA + 1)} {n : ℤ}
    (hY : 0 < O.Y) (h : O.KwTZ Dd t t' l n ≠ 0) : |(n : ℝ)| ≤ 18 * Dd * O.Y := by
  classical
  unfold KwTZ at h
  split_ifs at h with hc
  · obtain ⟨_, hD1, hD2, hdv⟩ := hc
    set d := prodTup (dPos t l)
    have hH : Hmin O.L O.A₀ O.Y (n / (d : ℤ)) (aProd (bPos t' l)) (aProd (bPos t l)) ≠ 0 :=
      fun h0 => h (by rw [h0, mul_zero])
    have hq : |((n / (d : ℤ) : ℤ) : ℝ) / O.Y| < 9 := by
      by_contra hc'
      push_neg at hc'
      apply hH
      unfold Hmin
      rw [psi1_eq_zero hc']
      simp
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hn : (n : ℝ) = (d : ℝ) * ((n / (d : ℤ) : ℤ) : ℝ) := by
      have := Int.ediv_mul_cancel hdv
      have : (n : ℝ) = (((n / (d : ℤ)) * (d : ℤ) : ℤ) : ℝ) := by rw [this]
      rw [this]; push_cast; ring
    rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY] at hq
    rw [hn, abs_mul, abs_of_nonneg hd0]
    have : (d : ℝ) * |((n / (d : ℤ) : ℤ) : ℝ)| ≤ (2 * Dd) * (9 * O.Y) :=
      mul_le_mul hD2.le hq.le (abs_nonneg _) (by linarith)
    linarith
  · exact absurd rfl h

theorem CH_ne {Dd : ℝ} {N : ℕ} {t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)}
    {g : Fin N → (O.J → Fin (O.nA + 1))} {w : Fin (N + 1) → ℤ × ℤ} (h : O.CH Dd t g w ≠ 0) :
    w 0 = (1, 0) ∧ ∀ e : Fin N,
      O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-detZ (w e.castSucc) (w e.succ)) ≠ 0 := by
  classical
  unfold CH at h
  split_ifs at h with hc h0 hN
  · refine ⟨h0, fun e he => h ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he, zero_mul])]; ring
  · exact absurd (by ring) h
  · exact absurd (by ring) h
  · exact absurd (by ring) h
  · exact absurd rfl h

/-- **As inclinações num passeio relativo realizado**: `|w_{j,2}| ≤ 4608·N·D·Y`. -/
theorem w2_cota (HS : O.HipSup) {Dd : ℝ} {N : ℕ} (hY : 0 < O.Y) (hA : 0 < Dd * O.Y * O.M)
    (hB : 0 < O.N) {H : O.RelW N} (had : O.admH H) (hCH : O.CH Dd H.2.1 H.2.2 H.1 ≠ 0)
    {v₀ : ℕ × ℕ} (hv₀ : v₀ ∈ basePts (Dd * O.Y * O.M) O.N)
    (hfb : fbox H.1 (Dd * O.Y * O.M) O.N v₀) (j : Fin (N + 1)) :
    |(((H.1 j).2 : ℤ) : ℝ)| ≤ 4608 * N * Dd * O.Y := by
  obtain ⟨hx, _, hcop⟩ := mem_basePts hv₀
  obtain ⟨h0, hK⟩ := CH_ne hCH
  have hpt : ∀ j, ∃ s : O.estadosL Dd, relV v₀ s.1.1 = H.1 j ∧ s.1.2 = H.2.1 j :=
    fun j => ponto_rel hx hcop hA hB (had.1 j) (had.2 j) (hfb j)
  choose F hF using hpt
  have hw : ∀ j, relV v₀ (F j).1.1 = H.1 j := fun j => (hF j).1
  have hxb : ∀ j, Dd * O.Y * O.M ≤ (((F j).1.1.1 : ℕ) : ℝ) ∧
      (((F j).1.1.1 : ℕ) : ℝ) ≤ 16 * (Dd * O.Y * O.M) := by
    intro j
    have hf := fbox_de_passeio hx hcop hA hB F j
    have gx := x_tau hx hcop (relV v₀ (F j).1.1)
    rw [gV_relV hx hcop] at gx
    simp only at gx
    push_cast at gx
    rw [gx]
    exact ⟨hf.1, hf.2.1⟩
  have hd : ∀ e : Fin N, |((detN (F e.castSucc).1.1 (F e.succ).1.1 : ℤ) : ℝ)| ≤ 18 * Dd * O.Y := by
    intro e
    rw [detN_rel hx hcop F hw e]
    have := KwTZ_det hY (hK e)
    exact this
  have hinc := inclinacao hA (fun j => (F j).1.1) hxb hd j
  have hv0 : (F 0).1.1 = v₀ := (eq_base_iff hx hcop).mpr (by rw [hw]; exact h0)
  simp only [hv0] at hinc
  have e2 : (H.1 j).2 = -detN v₀ (F j).1.1 := by
    rw [← hw j]; unfold relV; simp only; exact w2R_eq v₀ _
  rw [e2]
  push_cast
  rw [abs_neg]
  linarith

/-! ## 3. O item (d): a média nas bases -/

theorem nRuins_nonneg {n : ℕ} (Fam : Fin (n + 1) → Finset (ℝ × ℝ)) : 0 ≤ nRuins Fam := by
  unfold nRuins
  refine Finset.sum_nonneg (fun j _ => ?_)
  have : 0 ≤ ∑ p ∈ Fam j, 2 * (2 * |p.1| * 1024 + 2 * |p.2| + 1) :=
    Finset.sum_nonneg (fun p _ => by positivity)
  linarith

section defsCota
variable (O)

/-- A cota da discrepância de um passeio relativo (de `media_passeio`, com `W = 4608·N·D·Y`). -/
noncomputable def cotaH (C θ Dd : ℝ) (N K : ℕ) (H : O.RelW N) : ℝ :=
  K * (12 * errC C θ (Dd * O.Y * O.M) O.N (psH H.2.1 H.2.2) +
    120 * (∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1))) * (Dd * O.Y * O.M) * O.N *
      larg (4608 * N * Dd * O.Y) (Dd * O.Y * O.M) O.N K * (6 / Real.pi ^ 2) / K) +
  nRuins (fun j => O.famB (H.2.1 j)) *
    (30 * (∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1))) * (Dd * O.Y * O.M) * O.N *
      (6 / Real.pi ^ 2) / K + 2 * errC C θ (Dd * O.Y * O.M) O.N (psH H.2.1 H.2.2))

end defsCota

theorem cotaH_nonneg {C θ Dd : ℝ} (hC0 : 0 ≤ C) {N K : ℕ} (hY : 0 < O.Y)
    (hA : 0 < Dd * O.Y * O.M) (hB : 0 < O.N) (hD : 0 ≤ Dd) (H : O.RelW N) :
    0 ≤ O.cotaH C θ Dd N K H := by
  unfold cotaH larg
  have h1 := errC_nonneg (θ := θ) hC0 hA hB (psH H.2.1 H.2.2)
  have h2 := piP_nonneg (psH H.2.1 H.2.2)
  have h3 := nRuins_nonneg (fun j => O.famB (H.2.1 j))
  positivity

open Classical in
/-- **Item (d): a média nas bases** (Lichtman Prop. 10.2 para os caminhos):
`‖Σ_{v₀} Σ_{passeios} (Ψ_verd − Ψ_medio)‖ ≤ Σ_{H} ‖C_H‖·cotaH(H)`. -/
theorem media_bases {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C) (HS : O.HipSup) {Dd : ℝ} {N : ℕ}
    (hN : 0 < N) (hY : 0 < O.Y) (hD : 0 ≤ Dd) (hA2 : 2 ≤ Dd * O.Y * O.M) (hB2 : 2 ≤ O.N)
    {K : ℕ} (hK : 0 < K) :
    ‖∑ v₀ ∈ basePts (Dd * O.Y * O.M) O.N, ∑ f : Fin (N + 1) → O.estadosL Dd,
      ∑ g : Fin N → (O.J → Fin (O.nA + 1)),
        (O.PsiG bwVerd Dd N v₀ f g - O.PsiG bwMedio Dd N v₀ f g)‖ ≤
      ∑ H ∈ O.HH Dd N, ‖O.CH Dd H.2.1 H.2.2 H.1‖ * O.cotaH C θ Dd N K H := by
  have hA : 0 < Dd * O.Y * O.M := by linarith
  have hB : 0 < O.N := by linarith
  rw [soma_relativa HS hN hA hB]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun H hH => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hCH : O.CH Dd H.2.1 H.2.2 H.1 = 0
  · rw [hCH, norm_zero, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have had := admH_de_HH hH
  by_cases hex : ∃ v₀ ∈ basePts (Dd * O.Y * O.M) O.N, fbox H.1 (Dd * O.Y * O.M) O.N v₀
  · obtain ⟨v₀, hv, hfb⟩ := hex
    have hW := w2_cota HS hY hA hB had hCH hv hfb
    obtain ⟨h0, _⟩ := CH_ne hCH
    have := media_passeio hC hC0 hA2 hB2 (ps := psH H.2.1 H.2.2) (u := uH H.2.1 H.2.2 H.1)
      (psH_primo (g := H.2.2) had.1) (uH_prim (g := H.2.2) H.1 had.1 had.2) h0
      (fun j => whH_spec (had.2 j)) hW (fun j => O.bomR (H.2.1 j)) (fun j => O.famB (H.2.1 j))
      (fun j _ _ _ _ h1 h2 hev => O.bomR_const (H.2.1 j) h1 h2 hev) hK
    unfold cotaH
    exact this
  · rw [discr_vazio]
    · rw [abs_zero]; exact cotaH_nonneg hC0 hY hA hB hD H
    · intro v hv hq
      exact hex ⟨v, hv, hq.1⟩

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.w2_cota
#print axioms H1Lichtman.DadosOp.media_bases
