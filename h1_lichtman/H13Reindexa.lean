/-
# A soma sobre bases e passeios reindexada pelos passeios relativos   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continua". Décima peça do item (d) da etapa 1.3 (média nas bases): a soma dupla
  Σ_{v₀} Σ_{passeios} (Ψ_verd − Ψ_medio) é uma soma sobre os passeios relativos H = (w, t, g) de
  C_H vezes a discrepância de Cor. 10.1 do predicado Q_H (caixas + testes) — a forma em que entra
  `media_passeio`.

DEFINIÇÕES
  whH w        : um completamento ŵ com det(w, ŵ) = 1 (se w é primitivo).
  RelW O N     : passeios relativos (vetores relativos, tuplas, posições).
  relW v₀ f g  : o passeio relativo de (f, g) em relação a v₀.
  QH A B₀ H v  : fbox(w) ∧ ∀ j, bomR(t_j, M_j(r_v)).
  admH H       : tuplas em Tup e vetores primitivos.
  HH Dd N      : os passeios relativos que aparecem (imagem de base × passeio).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `fbox_de_passeio` : os vetores de um passeio de estados satisfazem as caixas relativas.
  * `ponto_rel` : se as caixas valem, o estado (G(v₀)w, t) existe;  `relW_inj` : unicidade.
  * `ponto_fibra` : a fibra de H sobre v₀ contribui C_H·[Q_H(v₀)]·([div] − π).
  * `admH_de_HH` : todo H de HH é admissível.
  * `soma_relativa` : (HipSup, N ≥ 1, D·Y·M > 0, N_y > 0)
        Σ_{v₀ ∈ base} Σ_{f, g} (Ψ_verd − Ψ_medio) = Σ_{H ∈ HH} C_H·discr_H.

HIPÓTESES (não provadas aqui)
  * `HipSup` (dos dados).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Prop. 10.2 (coordenadas relativas dos caminhos).
-/
import H13PsiRelativo
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- Um completamento escolhido de `w` (com `det(w, ŵ) = 1` quando `w` é primitivo). -/
noncomputable def whH (w : ℤ × ℤ) : ℤ × ℤ :=
  by classical exact if h : ∃ wh, detZ w wh = 1 then Classical.choose h else 0

theorem whH_spec {w : ℤ × ℤ} (h : Int.gcd w.1 w.2 = 1) : detZ w (whH w) = 1 := by
  classical
  have hex := existe_compl h
  unfold whH
  rw [dif_pos hex]
  exact Classical.choose_spec hex

namespace DadosOp

variable {O : DadosOp}

/-- Os passeios relativos: vetores relativos, tuplas e posições. -/
abbrev RelW (O : DadosOp) (N : ℕ) :=
  (Fin (N + 1) → ℤ × ℤ) × (Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) × (Fin N → (O.J → Fin (O.nA + 1)))

/-- O passeio relativo de um passeio em relação à base `v₀`. -/
noncomputable def relW {Dd : ℝ} {N : ℕ} (v₀ : ℕ × ℕ) (f : Fin (N + 1) → O.estadosL Dd)
    (g : Fin N → (O.J → Fin (O.nA + 1))) : O.RelW N :=
  (fun j => relV v₀ (f j).1.1, fun j => (f j).1.2, g)

/-- O predicado da base para um passeio relativo: caixas e testes. -/
def QH {N : ℕ} (A B₀ : ℝ) (H : O.RelW N) (v : ℕ × ℕ) : Prop :=
  fbox H.1 A B₀ v ∧ ∀ j, O.bomR (H.2.1 j) (mobR (H.1 j) (whH (H.1 j)) (rV v))

/-- Passeio relativo admissível: tuplas em `Tup` e vetores primitivos. -/
def admH {N : ℕ} (H : O.RelW N) : Prop :=
  (∀ j, H.2.1 j ∈ O.Tup (O.nA + 1)) ∧ ∀ j, Int.gcd (H.1 j).1 (H.1 j).2 = 1

section Real

variable {Dd : ℝ} {N : ℕ} {v₀ : ℕ × ℕ} (hx : 1 ≤ v₀.1) (hcop : Nat.Coprime v₀.1 v₀.2)
  (hA : 0 < Dd * O.Y * O.M) (hB : 0 < O.N)

include hx hcop hA hB in
/-- As caixas de um passeio de estados. -/
theorem fbox_de_passeio (f : Fin (N + 1) → O.estadosL Dd) :
    fbox (fun j => relV v₀ (f j).1.1) (Dd * O.Y * O.M) O.N v₀ := by
  intro j
  have hm := (mem_estadosL.mp (f j).2).1
  obtain ⟨h1, h2, _⟩ := hm
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp h1
  obtain ⟨b1, b2⟩ := Finset.mem_Icc.mp h2
  have gx := x_tau hx hcop (relV v₀ (f j).1.1)
  have gy := y_tau hx hcop (relV v₀ (f j).1.1)
  rw [gV_relV hx hcop] at gx gy
  simp only at gx gy
  push_cast at gx gy
  rw [← gx, ← gy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.ceil_le.mp a1
  · have := le_trans (Nat.cast_le (α := ℝ) |>.mpr a2)
      (Nat.floor_le (show (0 : ℝ) ≤ 16 * Dd * O.Y * O.M by nlinarith))
    linarith
  · exact Nat.ceil_le.mp b1
  · exact le_trans (Nat.cast_le (α := ℝ) |>.mpr b2) (Nat.floor_le (by positivity))

include hx hcop hA hB in
/-- **Um ponto de um passeio relativo**: se as caixas valem, o estado `(G(v₀)w, t)` existe. -/
theorem ponto_rel {w : ℤ × ℤ} {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1))
    (hg : Int.gcd w.1 w.2 = 1)
    (hb : Dd * O.Y * O.M ≤ (v₀.1 : ℝ) * tauR (rV v₀) w ∧ (v₀.1 : ℝ) * tauR (rV v₀) w ≤ 16 * (Dd * O.Y * O.M) ∧
      O.N ≤ (v₀.2 : ℝ) * tauR (rV v₀) w - (w.2 : ℝ) / v₀.1 ∧
      (v₀.2 : ℝ) * tauR (rV v₀) w - (w.2 : ℝ) / v₀.1 ≤ 2 * O.N) :
    ∃ s : O.estadosL Dd, relV v₀ s.1.1 = w ∧ s.1.2 = t := by
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have gx := x_tau hx hcop w
  have gy := y_tau hx hcop w
  set X := (gV v₀ w).1
  set Y := (gV v₀ w).2
  have hX0 : (0 : ℝ) < (X : ℝ) := by rw [gx]; linarith
  have hY0 : (0 : ℝ) < (Y : ℝ) := by rw [gy]; linarith
  have hXn : ((X.toNat : ℕ) : ℤ) = X := Int.toNat_of_nonneg (by exact_mod_cast hX0.le)
  have hYn : ((Y.toNat : ℕ) : ℤ) = Y := Int.toNat_of_nonneg (by exact_mod_cast hY0.le)
  have hXr : ((X.toNat : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hXn
  have hYr : ((Y.toNat : ℕ) : ℝ) = (Y : ℝ) := by exact_mod_cast hYn
  set v : ℕ × ℕ := (X.toNat, Y.toNat)
  have hrel : relV v₀ v = w := relV_gV hx hcop hXn hYn
  have hcopv : Nat.Coprime v.1 v.2 := by
    set d := Nat.gcd v.1 v.2
    have d1 : (d : ℤ) ∣ (v.1 : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have d2 : (d : ℤ) ∣ (v.2 : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have e1 : (d : ℤ) ∣ w.1 := by
      rw [← hrel]; unfold relV w1R
      exact dvd_sub (dvd_mul_of_dvd_right d2 _) (dvd_mul_of_dvd_right d1 _)
    have e2 : (d : ℤ) ∣ w.2 := by
      rw [← hrel]; unfold relV w2R
      exact dvd_sub (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
    have hbz := Int.gcd_eq_gcd_ab w.1 w.2
    rw [hg] at hbz
    have : (d : ℤ) ∣ 1 := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, hbz]
      exact dvd_add (dvd_mul_of_dvd_left e1 _) (dvd_mul_of_dvd_left e2 _)
    exact Int.natCast_dvd_natCast.mp this |> Nat.dvd_one.mp
  have hmem : ((v, t) : O.Est) ∈ O.estadosL Dd := by
    apply mem_estadosL.mpr
    refine ⟨⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hcopv⟩, ht⟩
    · apply Nat.ceil_le.mpr; show Dd * O.Y * O.M ≤ ((X.toNat : ℕ) : ℝ); rw [hXr, gx]; exact b1
    · apply Nat.le_floor; show ((X.toNat : ℕ) : ℝ) ≤ 16 * Dd * O.Y * O.M; rw [hXr, gx]; linarith
    · apply Nat.ceil_le.mpr; show (O.N : ℝ) ≤ ((Y.toNat : ℕ) : ℝ); rw [hYr, gy]; exact b3
    · apply Nat.le_floor; show ((Y.toNat : ℕ) : ℝ) ≤ 2 * O.N; rw [hYr, gy]; exact b4
  exact ⟨⟨(v, t), hmem⟩, hrel, rfl⟩

include hx hcop in
/-- Dois passeios com o mesmo passeio relativo são iguais. -/
theorem relW_inj {f f' : Fin (N + 1) → O.estadosL Dd} {g g' : Fin N → (O.J → Fin (O.nA + 1))}
    (h : relW v₀ f g = relW v₀ f' g') : f = f' ∧ g = g' := by
  unfold relW at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun z => z.2.1) h
  have h3 := congrArg (fun z => z.2.2) h
  simp only at h1 h2 h3
  refine ⟨funext (fun j => ?_), h3⟩
  have e1 := congrFun h1 j
  have e2 := congrFun h2 j
  have ev : (f j).1.1 = (f' j).1.1 :=
    rel_inj hx hcop (congrArg Prod.fst e1) (congrArg Prod.snd e1)
  exact Subtype.ext (Prod.ext ev e2)

include hx hcop hA hB in
open Classical in
/-- **A fibra de um passeio relativo sobre uma base**: no máximo um passeio, e a diferença dos
pesos verdadeiro e médio é `C_H·[Q_H(v₀)]·([div] − π)`. -/
theorem ponto_fibra (HS : O.HipSup) (hN : 0 < N) (w : Fin (N + 1) → ℤ × ℤ)
    (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) (g : Fin N → (O.J → Fin (O.nA + 1)))
    (had : O.admH (w, t, g)) :
    (∑ p ∈ (Finset.univ : Finset ((Fin (N + 1) → O.estadosL Dd) × (Fin N → (O.J → Fin (O.nA + 1))))).filter
        (fun p => relW v₀ p.1 p.2 = (w, t, g)),
      (O.PsiG bwVerd Dd N v₀ p.1 p.2 - O.PsiG bwMedio Dd N v₀ p.1 p.2)) =
    O.CH Dd t g w * (((by classical exact if O.QH (Dd * O.Y * O.M) O.N (w, t, g) v₀ then
      ((if divP (psH t g) (uH t g w) v₀ then (1 : ℝ) else 0) - ∏ p ∈ psH t g, (1 / ((p : ℝ) + 1)))
      else 0 : ℝ)) : ℂ) := by
  classical
  by_cases hfb : fbox w (Dd * O.Y * O.M) O.N v₀
  · have hpt : ∀ j, ∃ s : O.estadosL Dd, relV v₀ s.1.1 = w j ∧ s.1.2 = t j :=
      fun j => ponto_rel hx hcop hA hB (had.1 j) (had.2 j) (hfb j)
    choose F hF using hpt
    have hw : ∀ j, relV v₀ (F j).1.1 = w j := fun j => (hF j).1
    have ht : (fun j => (F j).1.2) = t := funext fun j => (hF j).2
    have hrel : relW v₀ F g = (w, t, g) := by
      unfold relW
      rw [ht]
      exact Prod.ext (funext hw) rfl
    rw [Finset.sum_eq_single_of_mem (F, g) (by simp [hrel])]
    swap
    · intro b hb hne
      exfalso
      have hb' := (Finset.mem_filter.mp hb).2
      rw [← hrel] at hb'
      obtain ⟨e1, e2⟩ := relW_inj hx hcop hb'
      exact hne (Prod.ext e1 e2)
    have hd : ∀ j, detZ (w j) (whH (w j)) = 1 := fun j => whH_spec (had.2 j)
    simp only
    rw [O.PsiG_fator bwVerd, O.PsiG_fator bwMedio, ← mul_sub,
      PsiG1_rel hx hcop hA F g hw HS hN hd, ht]
    by_cases hCH : O.CH Dd t g w = 0
    · rw [hCH]; simp
    have hc : ∀ e : Fin N, compat (g e) (t e.castSucc) (t e.succ) := by
      by_contra h; apply hCH; unfold CH; rw [if_neg h]
    have hcF : ∀ e : Fin N, compat (g e) (F e.castSucc).1.2 (F e.succ).1.2 := by
      intro e; rw [(hF _).2, (hF _).2]; exact hc e
    have hinj := born_inj HS F g hcF
    rw [NasG_verd hx hcop F g w hw, NasG_medio, ht] at *
    rw [ht] at hinj
    have hdv := divP_psH w hinj v₀
    have hpr := prod_psH (t := t) (g := g) hinj
    have hq : O.QH (Dd * O.Y * O.M) O.N (w, t, g) v₀ ↔
        ∀ j, O.bomR (t j) (mobR (w j) (whH (w j)) (rV v₀)) := by
      unfold QH; simp only; exact ⟨fun h => h.2, fun h => ⟨hfb, h⟩⟩
    have hbr : (∀ j, O.bomR ((fun j => (F j).1.2) j) (mobR (w j) (whH (w j)) (rV v₀))) ↔
        ∀ j, O.bomR (t j) (mobR (w j) (whH (w j)) (rV v₀)) := by
      constructor <;> intro h j <;> have := h j <;> simp only [(hF j).2] at this ⊢ <;> exact this
    by_cases hb : ∀ j, O.bomR (t j) (mobR (w j) (whH (w j)) (rV v₀))
    · rw [if_pos (hbr.mpr hb), if_pos (hq.mpr hb), ← hpr]
      by_cases hdd : divP (psH t g) (uH t g w) v₀
      · rw [if_pos (hdv.mp hdd), if_pos hdd]; push_cast; ring
      · rw [if_neg (fun h => hdd (hdv.mpr h)), if_neg hdd]; push_cast; ring
    · rw [if_neg (fun h => hb (hbr.mp h)), if_neg (fun h => hb (hq.mp h))]; simp
  · rw [Finset.sum_eq_zero]
    · rw [if_neg (fun h => hfb h.1)]; simp
    · intro p hp
      exfalso
      have hp' := (Finset.mem_filter.mp hp).2
      apply hfb
      have := fbox_de_passeio hx hcop hA hB p.1
      unfold relW at hp'
      have h1 := congrArg Prod.fst hp'
      simp only at h1
      rw [← h1]; exact this

end Real

section defsHH
variable (O)

open Classical in
/-- Os passeios relativos que aparecem: as imagens de (base, passeio). -/
noncomputable def HH (Dd : ℝ) (N : ℕ) : Finset (O.RelW N) :=
  ((basePts (Dd * O.Y * O.M) O.N) ×ˢ
    (Finset.univ : Finset ((Fin (N + 1) → O.estadosL Dd) × (Fin N → (O.J → Fin (O.nA + 1)))))).image
    (fun x => relW x.1 x.2.1 x.2.2)

end defsHH

theorem admH_de_HH {Dd : ℝ} {N : ℕ} {H : O.RelW N} (hH : H ∈ O.HH Dd N) : O.admH H := by
  classical
  unfold HH at hH
  obtain ⟨⟨v₀, f, g⟩, hm, rfl⟩ := Finset.mem_image.mp hH
  obtain ⟨hx, _, hcop⟩ := mem_basePts (Finset.mem_product.mp hm).1
  refine ⟨fun j => (mem_estadosL.mp (f j).2).2, fun j => ?_⟩
  exact gcd_w hx hcop (mem_estadosL.mp (f j).2).1.2.2

open Classical in
/-- **A soma dupla reindexada pelos passeios relativos**:
`Σ_{v₀} Σ_{passeios} (Ψ_verd − Ψ_medio) = Σ_H C_H·discr_H`. -/
theorem soma_relativa (HS : O.HipSup) {Dd : ℝ} {N : ℕ} (hN : 0 < N) (hA : 0 < Dd * O.Y * O.M)
    (hB : 0 < O.N) :
    ∑ v₀ ∈ basePts (Dd * O.Y * O.M) O.N, ∑ f : Fin (N + 1) → O.estadosL Dd,
      ∑ g : Fin N → (O.J → Fin (O.nA + 1)),
        (O.PsiG bwVerd Dd N v₀ f g - O.PsiG bwMedio Dd N v₀ f g) =
    ∑ H ∈ O.HH Dd N, O.CH Dd H.2.1 H.2.2 H.1 *
      ((discr (Dd * O.Y * O.M) O.N (psH H.2.1 H.2.2) (uH H.2.1 H.2.2 H.1)
        (∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1))) (O.QH (Dd * O.Y * O.M) O.N H) : ℝ) : ℂ) := by
  have step : ∀ v₀ ∈ basePts (Dd * O.Y * O.M) O.N,
      ∑ f : Fin (N + 1) → O.estadosL Dd, ∑ g : Fin N → (O.J → Fin (O.nA + 1)),
        (O.PsiG bwVerd Dd N v₀ f g - O.PsiG bwMedio Dd N v₀ f g) =
      ∑ H ∈ O.HH Dd N, O.CH Dd H.2.1 H.2.2 H.1 * (((if O.QH (Dd * O.Y * O.M) O.N H v₀ then
        ((if divP (psH H.2.1 H.2.2) (uH H.2.1 H.2.2 H.1) v₀ then (1 : ℝ) else 0) -
          ∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1))) else 0 : ℝ)) : ℂ) := by
    intro v₀ hv₀
    obtain ⟨hx, _, hcop⟩ := mem_basePts hv₀
    rw [← Fintype.sum_prod_type' (f := fun f g =>
      O.PsiG bwVerd Dd N v₀ f g - O.PsiG bwMedio Dd N v₀ f g)]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin (N + 1) → O.estadosL Dd) ×
        (Fin N → (O.J → Fin (O.nA + 1))) => relW v₀ p.1 p.2) (t := O.HH Dd N)
      (fun p _ => by
        unfold HH
        exact Finset.mem_image.mpr ⟨(v₀, p), Finset.mem_product.mpr ⟨hv₀, Finset.mem_univ _⟩, rfl⟩)]
    refine Finset.sum_congr rfl (fun H hH => ?_)
    obtain ⟨w, t, g⟩ := H
    have := ponto_fibra hx hcop hA hB HS hN w t g (admH_de_HH hH)
    convert this using 1
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  rw [← Finset.mul_sum, ← soma_eq_discr]
  push_cast
  rfl

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.ponto_fibra
#print axioms H1Lichtman.DadosOp.soma_relativa
