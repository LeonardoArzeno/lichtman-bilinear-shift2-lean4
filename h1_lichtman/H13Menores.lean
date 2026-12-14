/-
# A Proposição 9.1 de Lichtman (arcos menores) a partir do Lema A.1 de Lü–Wang–Wu   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Fecho da sub-etapa 1.3: `MenoresReduzida`
  (H1Reducao) a partir de `menores_escala` (H13Escala) e da verificação do regime para L grande
  (H13RegimeA–E).

DEFINIÇÕES
  * nenhuma nova. Escolhas: δ' = min(δ, 1), jj = (1 − 2β)/4, γ₀ = β/2 + 3/4, A₁ = A + 2C + 3,
    k = ⌈(4A₁ + 9)/jj⌉ + 1, A₀ = (4A₁ + 8)/2 + 2, c₂ = 6A₀ + k + 1, K = 1.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `ev_Regime` : com essas escolhas (0 < α < β < 1/2, β < ζ, 0 < δ' ≤ 1, C₁ ≥ 0), as
        desigualdades `Regime … L` valem para todo L suficientemente grande.
  * `menores_de_lemaA1` : se 0 < α < β < 1/2, β < ζ, η é partição da unidade e vale o Lema A.1
        de Lü–Wang–Wu com constante C₁ ≥ 0, então `MenoresReduzida α β ζ η`
        (Lichtman, Proposição 9.1, forma (9.4), deslocamento 2).

HIPÓTESES (não provadas aqui)
  * `LemaA1 C₁` : Lema A.1 de Lü–Wang–Wu (hipótese própria, H13LemaA1).

DE ONDE VÊM AS HIPÓTESES
  * Lü–Wang–Wu, Apêndice A (equidistribuição de pontos primitivos em classes de SL₂(ℤ/S)).
-/
import H13RegimeE
import Mathlib.Tactic

open Filter Topology

namespace H1Lichtman

open CotaDoVazamento

/-- **O regime vale para L grande** (com as escolhas das constantes do enunciado). -/
theorem ev_Regime {α β ζ δ' C A A₀ A₁ c₂ jj γ₀ C₁ : ℝ} {k : ℕ}
    (hα : 0 < α) (hαβ : α < β) (hβ : β < 1 / 2) (hζ : β < ζ) (hδ' : 0 < δ') (hδ1 : δ' ≤ 1)
    (hjj : jj = (1 - 2 * β) / 4) (hγ₀ : γ₀ = β / 2 + 3 / 4) (hC₁ : 0 ≤ C₁)
    (hA₁ : A + 2 * C + 1 ≤ A₁) (hA₁0 : 0 ≤ A₁) (hk : 1 ≤ k) (hjk : 4 * A₁ + 8 + 1 ≤ jj * k)
    (hA₀ : A₀ = (4 * A₁ + 8) / 2 + 2) (hc₂ : c₂ = 6 * A₀ + k + 1) :
    ∀ᶠ L : ℝ in atTop, Regime α β ζ δ' C A A₀ A₁ c₂ jj γ₀ C₁ k L := by
  have hβ0 : 0 ≤ β := by linarith
  have hjj0 : 0 ≤ jj := by rw [hjj]; linarith
  have hjj12 : jj < 1 / 2 := by rw [hjj]; linarith
  have hβj : β + jj < 1 / 2 := by rw [hjj]; linarith
  have hγ1 : γ₀ < 1 := by rw [hγ₀]; linarith
  have hγ0 : 0 ≤ γ₀ := by rw [hγ₀]; linarith
  have hγ12 : 1 / 2 < γ₀ := by rw [hγ₀]; linarith
  have hβγ : β + 1 / 2 < γ₀ := by rw [hγ₀]; linarith
  have hα1 : α < 1 := by linarith
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; linarith
  have hGpos : 0 ≤ 4 * A₁ + 8 := by linarith
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have hCB : 2 * (β - A₀) < -(4 * A₁ + 8) := by rw [hA₀]; linarith
  have hRC : 6 * A₀ + k < c₂ := by rw [hc₂]; linarith
  have hRc : 3 * A₀ + (k : ℝ) / 2 < c₂ := by
    rw [hc₂]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  filter_upwards [eventually_ge_atTop (13 : ℝ), (tendsto_rpow_atTop hα).eventually_ge_atTop 100,
    ev_z hβ0 hζ, ev_N2 hδ', ev_R1, ev_r2 hα, ev_cr hα hc₂0, ev_r0L hα hα1,
    ev_CB hα hβ0 hCB k, ev_E1 hα hjj0 hk hjk hGpos, ev_B1 hα hjj0 hk hjk,
    ev_M1 (G := 4 * A₁ + 8) hα hA₀0 hk, ev_RC hk hA₀0 hRC, ev_Rc hk hA₀0 hRc,
    ev_Z hjj0 hjj12 k, ev_ZΔ hα hjj0 hjj12 k, ev_big hα hα1 (by linarith : 0 ≤ c₂ + A₁),
    ev_tau hδ' hδ1 hγ1 hγ0 hC₁ hA₁0, ev_gPP hβ0 hjj0 hjj12.le hβγ k,
    ev_gW0 hβ0 hjj0 hβj.le hγ12 k, ev_gFQ hβ0 hjj0 hβj.le hγ12 k, ev_gW hA₀0 hγ12 hk,
    ev_ce hβ0 hjj0 hβj k, ev_T3 hβj hβ0 hjj0 hA₁ hk,
    ev_T2 (α := α) (β := β) (jj := jj) (δ' := δ') (γ₀ := γ₀) (C := C) (A := A) (A₀ := A₀) (C₁ := C₁)
      hα hβ0 hjj0 (by linarith) (by linarith) hδ' hγ1 hA₀0 hC₁ hk,
    ev_g18 hβ0 hjj0 hβj.le hγ12 k, ev_gSb (γ₀ := γ₀) hβ0 hjj0 (by linarith) k hk,
    ev_gNb (γ₀ := γ₀) hβ0 hjj0 (by linarith) hγ12 k, ev_gκV (γ₀ := γ₀) hjj0 (by linarith) k,
    ev_gTup (γ₀ := γ₀) hβ0 hjj0 (by linarith) k, ev_gAf (β := β) (γ₀ := γ₀) (by linarith) k,
    ev_gV (γ₀ := γ₀) (by linarith) k,
    ev_T1 (α := α) (β := β) (jj := jj) (C := C) (A := A) (A₀ := A₀) hα hβ0 (by linarith) hjj0
      (by linarith) hA₀0 k]
    with L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
      h26 h27 h28 h29 h30 h31 h32 h33
  exact {
    L13 := h1, La := h2, z := h3, N2 := h4, R1 := h5, r2 := h6, cr := h7, r0L := h8, CB := h9,
    E1 := h10, B1 := h11, M1 := h12, RC := h13, Rc := h14, Z := h15, ZΔ := h16, big := h17,
    tau := h18, gPP := h19, gW0 := h20.2, gFQ := h21, gKp := h20.1, gW := h22, ce := h23,
    T3 := h24, T2 := h25, g18 := h26, gSb := h27, gNb := h28, gκV := h29, gTup := h30,
    gAf := h31, gV := h32, T1 := h33 }

/-- **A Proposição 9.1 de Lichtman na forma (9.4), deslocamento 2** (`MenoresReduzida`), a partir
do Lema A.1 de Lü–Wang–Wu, para 0 < α < β < 1/2 e β < ζ. -/
theorem menores_de_lemaA1 {α β ζ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β < 1 / 2) (hζ : β < ζ)
    {η : ℝ → ℝ} (hη : ParticaoUnidade η) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hA1 : LemaA1 C₁) :
    MenoresReduzida α β ζ η := by
  intro A δ C hA hδ hC
  set δ' := min δ 1 with hδ'd
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ1 : δ' ≤ 1 := min_le_right _ _
  have hδδ : δ' ≤ δ := min_le_left _ _
  set jj := (1 - 2 * β) / 4 with hjjd
  set γ₀ := β / 2 + 3 / 4 with hγ₀d
  set A₁ := A + 2 * C + 3 with hA₁d
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁d]; linarith
  have hjj0 : 0 < jj := by rw [hjjd]; linarith
  set k : ℕ := ⌈(4 * A₁ + 8 + 1) / jj⌉₊ + 1 with hkd
  have hk : 1 ≤ k := by rw [hkd]; omega
  have hjk : 4 * A₁ + 8 + 1 ≤ jj * k := by
    have h1 : (4 * A₁ + 8 + 1) / jj ≤ ⌈(4 * A₁ + 8 + 1) / jj⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(4 * A₁ + 8 + 1) / jj⌉₊ : ℕ) : ℝ) ≤ k := by rw [hkd]; push_cast; linarith
    rw [div_le_iff₀ hjj0] at h1
    nlinarith
  set A₀ := (4 * A₁ + 8) / 2 + 2 with hA₀d
  have hA₀ : 0 < A₀ := by rw [hA₀d]; linarith
  set c₂ := 6 * A₀ + k + 1 with hc₂d
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂d]; positivity
  have hev := ev_Regime (ζ := ζ) (C := C) (A := A) (C₁ := C₁) hα hαβ hβ hζ hδ' hδ1 hjjd hγ₀d hC₁
    (by rw [hA₁d]; linarith) hA₁0 hk hjk hA₀d hc₂d
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨A₀, hA₀, k, hk, 1, max (Real.exp L₀) (Real.exp 1), zero_le_one, ?_⟩
  intro x hx J hJk hJB hJgap M N hM hN hMN1 hMN2 u₁ v₁ u₂ v₂ hbx1 hbx2 b hb j
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxL : Real.exp L₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hLx : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxL
  have hRg := hL₀ (Real.log x) hLx
  have hL1 : 1 ≤ Real.log x := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hRHS0 : 0 ≤ (1 : ℝ) * (M * N) * (2 : ℝ) ^ j * (Real.log x) ^ (-A) := by
    have hM0 : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 δ) hM
    have hN0 : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 δ) hN
    have : 0 ≤ (Real.log x) ^ (-A) := Real.rpow_nonneg (by linarith) _
    have : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
    positivity
  set D : Dados := Dados.mk α ζ x η J u₁ v₁ u₂ v₂ b ((2 : ℝ) ^ j) (Real.log x) A₀ with hD
  by_cases hS0 : D.SminPrim = 0
  · rw [hS0, norm_zero]; exact hRHS0
  · have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hY1, hY2⟩ := D.escala_de_Smin (β := β) hxe hJB hJne (zpow_pos (by norm_num) j) hη.2.1 hS0
    have h := DadosOp.menores_escala (δ := δ) hη hA1 hC₁ hA₀ hA₁0 hc₂0 hδ' hδδ hk hxe hRg hJk hJB hJgap
      hM hN hMN1 hMN2 hbx1 hbx2 hb hY1 hY2
    rw [one_mul]; exact h

end H1Lichtman

#print axioms H1Lichtman.ev_Regime
#print axioms H1Lichtman.menores_de_lemaA1
