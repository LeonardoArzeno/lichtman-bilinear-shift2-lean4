/-
# Ψ₁ de um passeio em coordenadas relativas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continua". Nona peça do item (d) da etapa 1.3 (média nas bases): para um passeio
  cujos vetores são G(v₀)w_j, o peso Ψ₁ (peso de nascimento 1) é o indicador dos testes de bom estado
  em M_j(r_{v₀}) vezes uma constante C_H que só depende do passeio relativo H = (w, t, g).

DEFINIÇÕES
  promoZ t g w e p : em toda saída guardada de p antes de e, p | det(w_{e₀}, w_{e+1}).
  promoFZ t g w e i : 1 se o primo que chega não está guardado; senão [promoZ].
  CH Dd t g w      = [compat]·[w_0 = (1,0)]·[w_N = (1,0)]·∏_e (KwTZ(t_e, t_{e+1}, g_e, −det(w_e, w_{e+1}))·∏_i promoFZ).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado; v₀ primitivo, x₀ ≥ 1)
  * `relV_self`, `eq_base_iff` : v = v₀ ⟺ relV v₀ v = (1, 0).
  * `prod_testes` : (N ≥ 1) ∏_e [P_e ∧ P_{e+1}] = [∀ j, P_j].
  * `detN_rel`, `bomL_rel`, `promo_rel` : determinantes, testes e promoções em coordenadas relativas.
  * `PsiG1_rel` : (HipSup, N ≥ 1, D·Y·M > 0, det(w_j, ŵ_j) = 1, relV v₀ v_j = w_j)
        Ψ₁(v₀, f, g) = [∀ j, bomR(t_j, M_j(r_{v₀}))]·CH(t, g, w).

HIPÓTESES (não provadas aqui)
  * `HipSup` (dos dados).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman §10 (coordenadas relativas) e §11 (as retas guardadas).
-/
import H13Nascimentos
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. A constante de um passeio relativo -/

section defsC
variable (O)

/-- A condição da reta de um primo promovido, em coordenadas relativas. -/
def promoZ {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) (g : Fin N → (O.J → Fin (O.nA + 1)))
    (w : Fin (N + 1) → ℤ × ℤ) (e : Fin N) (p : ℕ) : Prop :=
  ∀ e₀ : Fin N, e₀ < e → ∀ i : O.J, (∃ e' : Fin N, e₀ < e' ∧ arrS t g e' i = depS t g e₀ i) →
    depS t g e₀ i = p → (∀ e₁ : Fin N, e₀ < e₁ → e₁ < e → ∀ i' : O.J, p ≠ arrS t g e₁ i') →
    (p : ℤ) ∣ detZ (w e₀.castSucc) (w e.succ)

open Classical in
/-- O fator de promoção em coordenadas relativas. -/
noncomputable def promoFZ {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) (w : Fin (N + 1) → ℤ × ℤ) (e : Fin N) (i : O.J) : ℝ :=
  if pendS t g e (arrS t g e i) then (if O.promoZ t g w e (arrS t g e i) then 1 else 0) else 1

open Classical in
/-- **A constante de um passeio relativo** `H = (w, t, g)`: as arestas com os determinantes
relativos e as promoções, sem os testes de bom estado. -/
noncomputable def CH (Dd : ℝ) {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) (w : Fin (N + 1) → ℤ × ℤ) : ℂ :=
  if ∀ e : Fin N, compat (g e) (t e.castSucc) (t e.succ) then
    (if w 0 = (1, 0) then (1 : ℂ) else 0) * (if w (Fin.last N) = (1, 0) then (1 : ℂ) else 0) *
      ∏ e : Fin N, (O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-detZ (w e.castSucc) (w e.succ)) *
        ((∏ i : O.J, O.promoFZ t g w e i : ℝ) : ℂ))
  else 0

end defsC

/-! ## 2. As peças em coordenadas relativas -/

theorem relV_self {v : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) : relV v v = (1, 0) := by
  have e := y0V_spec hx hcop
  unfold relV w1R w2R
  refine Prod.ext ?_ ?_
  · simp only; linear_combination -e
  · simp only; ring

theorem eq_base_iff {v₀ v : ℕ × ℕ} (hx : 1 ≤ v₀.1) (hcop : Nat.Coprime v₀.1 v₀.2) :
    v = v₀ ↔ relV v₀ v = (1, 0) := by
  constructor
  · rintro rfl; exact relV_self hx hcop
  · intro h
    rw [← relV_self hx hcop] at h
    exact rel_inj hx hcop (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- O produto dos testes nas arestas é o teste em todos os estados. -/
theorem prod_testes {N : ℕ} (hN : 0 < N) (P : Fin (N + 1) → Prop) [DecidablePred P] :
    (∏ e : Fin N, (if P e.castSucc ∧ P e.succ then (1 : ℂ) else 0)) =
      if ∀ j, P j then 1 else 0 := by
  by_cases h : ∀ j, P j
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun e _ => by rw [if_pos ⟨h _, h _⟩])
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    by_cases hjN : j.1 < N
    · apply Finset.prod_eq_zero (Finset.mem_univ ⟨j.1, hjN⟩)
      rw [if_neg]
      rintro ⟨h1, _⟩
      have e : (⟨j.1, hjN⟩ : Fin N).castSucc = j := Fin.ext rfl
      rw [e] at h1
      exact hj h1
    · have hj2 := j.2
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨N - 1, by omega⟩)
      rw [if_neg]
      rintro ⟨_, h2⟩
      have e : (⟨N - 1, by omega⟩ : Fin N).succ = j := Fin.ext (by simp; omega)
      rw [e] at h2
      exact hj h2

section Rel

variable {Dd : ℝ} {N : ℕ} {v₀ : ℕ × ℕ} (hx : 1 ≤ v₀.1) (hcop : Nat.Coprime v₀.1 v₀.2)
  (hA : 0 < Dd * O.Y * O.M) (f : Fin (N + 1) → O.estadosL Dd) (g : Fin N → (O.J → Fin (O.nA + 1)))
  {w : Fin (N + 1) → ℤ × ℤ} (hw : ∀ j, relV v₀ (f j).1.1 = w j)

include hA in
theorem estL_x (j : Fin (N + 1)) : 1 ≤ (f j).1.1.1 ∧ Nat.Coprime (f j).1.1.1 (f j).1.1.2 := by
  obtain ⟨⟨h1, _⟩, _⟩ := mem_estadosL.mp (f j).2 |>.1 |> fun h => (⟨⟨h.1, h.2.1⟩, h.2.2⟩ :
    (_ ∧ _) ∧ _)
  have hc := (mem_estadosL.mp (f j).2).1.2.2
  have hx1 := (Finset.mem_Icc.mp h1).1
  have : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; exact hA)
  exact ⟨le_trans this hx1, hc⟩

include hx hcop hw in
theorem detN_rel (e : Fin N) :
    detN (f e.castSucc).1.1 (f e.succ).1.1 = -detZ (w e.castSucc) (w e.succ) := by
  rw [detN_relV hx hcop, hw, hw]

include hx hcop hA hw in
theorem bomL_rel {wh : Fin (N + 1) → ℤ × ℤ} (hd : ∀ j, detZ (w j) (wh j) = 1) (j : Fin (N + 1)) :
    O.bomL (f j).1 ↔ O.bomR (f j).1.2 (mobR (w j) (wh j) (rV v₀)) := by
  obtain ⟨hx', hcop'⟩ := estL_x hA f j
  have hg := gV_relV hx hcop (f j).1.1
  rw [hw j] at hg
  exact bomL_gV hx hcop (hd j) hx' hcop' (congrArg Prod.fst hg).symm (congrArg Prod.snd hg).symm
    (f j).1.2

include hx hcop hA hw in
theorem promo_rel (HS : O.HipSup) (e : Fin N) (i : O.J) :
    O.promoF (fun j => (f j).1.2) g (fun j => (f j).1.1) e i =
      O.promoFZ (fun j => (f j).1.2) g w e i := by
  classical
  unfold promoF promoFZ
  by_cases hp : pendS (fun j => (f j).1.2) g e (arrS (fun j => (f j).1.2) g e i)
  · rw [if_pos hp, if_pos hp]
    have hiff : promoS (fun j => (f j).1.2) g (fun j => (f j).1.1) e
        (arrS (fun j => (f j).1.2) g e i) (f e.succ).1.1 ↔
        O.promoZ (fun j => (f j).1.2) g w e (arrS (fun j => (f j).1.2) g e i) := by
      unfold promoS promoZ
      refine forall_congr' (fun e₀ => imp_congr_right (fun _ => forall_congr' (fun i₀ =>
        imp_congr_right (fun _ => ?_))))
      constructor
      · intro h hd hna
        have hl := h hd hna
        -- o primo é primo
        have hpr : (arrS (fun j => (f j).1.2) g e i).Prime := by
          rw [← hd]
          exact prime_of_mem_Pint (((mem_Tup.mp (mem_estadosL.mp (f e₀.castSucc).2).2) i₀).1 _)
        have nz : ∀ j, ¬ (((arrS (fun j => (f j).1.2) g e i : ℕ) : ℤ) ∣ ((f j).1.1.1 : ℤ) ∧
            ((arrS (fun j => (f j).1.2) g e i : ℕ) : ℤ) ∣ ((f j).1.1.2 : ℤ)) := by
          intro j ⟨a, b⟩
          have hcj := (estL_x hA f j).2
          have : (arrS (fun j => (f j).1.2) g e i) ∣ Nat.gcd (f j).1.1.1 (f j).1.1.2 :=
            Nat.dvd_gcd (Int.natCast_dvd_natCast.mp a) (Int.natCast_dvd_natCast.mp b)
          rw [hcj] at this
          exact hpr.one_lt.ne' (Nat.dvd_one.mp this)
        have := (linP_iff hpr (nz _) (nz _)).mp hl
        rw [detN_relV hx hcop, hw, hw] at this
        exact (dvd_neg).mp this
      · intro h hd hna
        have hz := h hd hna
        have hpr : (arrS (fun j => (f j).1.2) g e i).Prime := by
          rw [← hd]
          exact prime_of_mem_Pint (((mem_Tup.mp (mem_estadosL.mp (f e₀.castSucc).2).2) i₀).1 _)
        have nz : ∀ j, ¬ (((arrS (fun j => (f j).1.2) g e i : ℕ) : ℤ) ∣ ((f j).1.1.1 : ℤ) ∧
            ((arrS (fun j => (f j).1.2) g e i : ℕ) : ℤ) ∣ ((f j).1.1.2 : ℤ)) := by
          intro j ⟨a, b⟩
          have hcj := (estL_x hA f j).2
          have : (arrS (fun j => (f j).1.2) g e i) ∣ Nat.gcd (f j).1.1.1 (f j).1.1.2 :=
            Nat.dvd_gcd (Int.natCast_dvd_natCast.mp a) (Int.natCast_dvd_natCast.mp b)
          rw [hcj] at this
          exact hpr.one_lt.ne' (Nat.dvd_one.mp this)
        apply (linP_iff hpr (nz _) (nz _)).mpr
        rw [detN_relV hx hcop, hw, hw]
        exact (dvd_neg).mpr hz
    by_cases h : promoS (fun j => (f j).1.2) g (fun j => (f j).1.1) e
        (arrS (fun j => (f j).1.2) g e i) (f e.succ).1.1
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  · rw [if_neg hp, if_neg hp]

/-! ## 3. Ψ₁ em coordenadas relativas -/

include hx hcop hA hw in
/-- **Ψ₁ de um passeio de vetores `G(v₀)w_j`** = [testes bons em `M_j(r_{v₀})`]·C_H. -/
theorem PsiG1_rel (HS : O.HipSup) (hN : 0 < N) {wh : Fin (N + 1) → ℤ × ℤ}
    (hd : ∀ j, detZ (w j) (wh j) = 1) :
    O.PsiG (fun _ _ => 1) Dd N v₀ f g =
      (by classical exact if ∀ j, O.bomR (f j).1.2 (mobR (w j) (wh j) (rV v₀)) then (1 : ℂ) else 0) *
        O.CH Dd (fun j => (f j).1.2) g w := by
  classical
  rw [PsiG1_eq]
  unfold CH
  by_cases hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2
  · rw [if_pos hc, if_pos hc]
    have he0 : (f 0).1.1 = v₀ ↔ w 0 = (1, 0) := by rw [eq_base_iff hx hcop, hw]
    have heN : (f (Fin.last N)).1.1 = v₀ ↔ w (Fin.last N) = (1, 0) := by
      rw [eq_base_iff hx hcop, hw]
    have hK : ∀ e : Fin N, O.KwL Dd (f e.castSucc).1 (g e) (f e.succ).1 *
        ((∏ i : O.J, O.promoF (fun j => (f j).1.2) g (fun j => (f j).1.1) e i : ℝ) : ℂ) =
        (if O.bomR (f e.castSucc).1.2 (mobR (w e.castSucc) (wh e.castSucc) (rV v₀)) ∧
            O.bomR (f e.succ).1.2 (mobR (w e.succ) (wh e.succ) (rV v₀)) then (1 : ℂ) else 0) *
          (O.KwTZ Dd (f e.castSucc).1.2 (f e.succ).1.2 (g e) (-detZ (w e.castSucc) (w e.succ)) *
            ((∏ i : O.J, O.promoFZ (fun j => (f j).1.2) g w e i : ℝ) : ℂ)) := by
      intro e
      rw [KwL_eq, detN_rel hx hcop f hw e]
      have hb1 := bomL_rel hx hcop hA f hw hd e.castSucc
      have hb2 := bomL_rel hx hcop hA f hw hd e.succ
      have hpr : (∏ i : O.J, O.promoF (fun j => (f j).1.2) g (fun j => (f j).1.1) e i) =
          ∏ i : O.J, O.promoFZ (fun j => (f j).1.2) g w e i :=
        Finset.prod_congr rfl (fun i _ => promo_rel hx hcop hA f g hw HS e i)
      rw [hpr]
      by_cases hb : O.bomL (f e.castSucc).1 ∧ O.bomL (f e.succ).1
      · rw [if_pos hb, if_pos ⟨hb1.mp hb.1, hb2.mp hb.2⟩]; ring
      · rw [if_neg hb, if_neg (fun h => hb ⟨hb1.mpr h.1, hb2.mpr h.2⟩)]; ring
    simp_rw [hK]
    rw [Finset.prod_mul_distrib, prod_testes hN
      (fun j => O.bomR (f j).1.2 (mobR (w j) (wh j) (rV v₀)))]
    by_cases h0 : w 0 = (1, 0)
    · by_cases hN' : w (Fin.last N) = (1, 0)
      · rw [if_pos (he0.mpr h0), if_pos (heN.mpr hN'), if_pos h0, if_pos hN']; ring
      · rw [if_neg (fun h => hN' (heN.mp h)), if_neg hN']; ring
    · rw [if_neg (fun h => h0 (he0.mp h)), if_neg h0]; ring
  · rw [if_neg hc, if_neg hc, mul_zero]

end Rel

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.PsiG1_rel
#print axioms H1Lichtman.DadosOp.prod_testes
