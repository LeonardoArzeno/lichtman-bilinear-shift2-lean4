/-
# Os arcos maiores: o erro das aproximações dentro das células   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Em cada célula c do lado u (a_g/Y, m/M, n/N em
  intervalos de razão 1 + ε), o peso η(a_g/Y)e(2βa_g) é trocado pelo valor no canto da célula e o
  núcleo Φ_ω((u − u')/Y) por Φ_ω(w_c·X·(log u − log u')). Este arquivo dá as definições das células
  e as estimativas pontuais usadas no erro dessa troca.

DEFINIÇÕES
  chave x   = (cel(a_g/Y), cel(m/M), cel(n/N)),   w_c = (1 + ε)^{c₁ + c₂ + c₃}.
  Wuc c x   = η((1 + ε)^{c₁})·ν(m)·b(n)·e((j/q)·a_g(mn + 2))·e(2β·Y(1 + ε)^{c₁}).
  Main c    = Σ_{x na célula c} Σ_{y} Wuc c x·Wv y·Φ_{βY}(w_c·X·(log u_x − log u_y)),  X = MN.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `aprox_linear` : |X(w − w') − w·X(log w − log w')| ≤ 1296/X quando |X(log w − log w')| ≤ 9.
  * `nucleo_fora`  : |X(w − w')| > 216 ⟹ |w_c·X(log w − log w')| ≥ 9.
  * `norm_peso_le`, `norm_Wv_le`, `norm_Wuc_le` : os pesos têm norma ≤ Lc (0 ≤ η ≤ 1, |b| ≤ Lc).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1ArcoB
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Dois fatos sobre o núcleo -/

theorem aprox_linear {X w w' : ℝ} (hX : 18 ≤ X) (hw : 1 ≤ w) (hw16 : w ≤ 16) (hw' : 1 ≤ w')
    (hσ : |X * (Real.log w - Real.log w')| ≤ 9) :
    |X * (w - w') - w * (X * (Real.log w - Real.log w'))| ≤ 1296 / X := by
  have hX0 : 0 < X := by linarith
  set d := Real.log w - Real.log w' with hd
  have hd9 : |d| ≤ 9 / X := by
    rw [le_div_iff₀ hX0]
    rw [abs_mul, abs_of_pos hX0] at hσ; linarith
  have hd1 : |d| ≤ 1 / 2 := hd9.trans (by rw [div_le_iff₀ hX0]; linarith)
  have hw'e : w' = w * Real.exp (-d) := by
    rw [hd, neg_sub, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
    field_simp
  have hT : |Real.exp (-d) - 1 - (-d)| ≤ (-d) ^ 2 :=
    Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg]; linarith)
  have e : X * (w - w') - w * (X * d) = -(X * w) * (Real.exp (-d) - 1 - (-d)) := by
    rw [hw'e]; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < X * w)]
  have hd2 : (-d) ^ 2 ≤ (9 / X) ^ 2 := by
    rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg d) hd9 2
  calc X * w * |Real.exp (-d) - 1 - -d| ≤ X * 16 * (9 / X) ^ 2 := by
        have h1 : X * w ≤ X * 16 := mul_le_mul_of_nonneg_left hw16 hX0.le
        exact mul_le_mul h1 (hT.trans hd2) (abs_nonneg _) (by positivity)
    _ = 1296 / X := by field_simp; ring

theorem nucleo_fora {X w w' wc : ℝ} (hX : 18 ≤ X) (hw : 1 ≤ w) (hw16 : w ≤ 16) (hw' : 1 ≤ w')
    (hwc1 : 1 ≤ wc) (h216 : 216 < |X * (w - w')|) :
    9 ≤ |wc * (X * (Real.log w - Real.log w'))| := by
  by_contra hlt
  push Not at hlt
  have hX0 : 0 < X := by linarith
  have hσ : |X * (Real.log w - Real.log w')| ≤ 9 := by
    rw [abs_mul (wc), abs_of_pos (by linarith : (0 : ℝ) < wc)] at hlt
    have : |X * (Real.log w - Real.log w')| ≤ wc * |X * (Real.log w - Real.log w')| :=
      le_mul_of_one_le_left (abs_nonneg _) hwc1
    linarith
  have h1 := aprox_linear hX hw hw16 hw' hσ
  have h2 : |w * (X * (Real.log w - Real.log w'))| ≤ 144 := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < w)]
    nlinarith [abs_nonneg (X * (Real.log w - Real.log w'))]
  have h3 : 1296 / X ≤ 72 := by rw [div_le_iff₀ hX0]; linarith
  have := abs_sub_abs_le_abs_sub (X * (w - w')) (w * (X * (Real.log w - Real.log w')))
  linarith

/-! ## 2. As definições das células -/

namespace Dados

variable (D : Dados)

/-- A chave da célula de `x = (g, P)`. -/
noncomputable def chave (ε M N : ℝ) (x : (D.J → ℕ) × (ℕ × ℕ)) : ℕ × ℕ × ℕ :=
  (cel ε ((aProd x.1 : ℝ) / D.Y), cel ε ((x.2.1 : ℝ) / M), cel ε ((x.2.2 : ℝ) / N))

/-- O peso do lado u aproximado no canto da célula. -/
noncomputable def Wuc (ε β : ℝ) (j₀ : ℤ) (q : ℕ) (c : ℕ × ℕ × ℕ)
    (x : (D.J → ℕ) × (ℕ × ℕ)) : ℂ :=
  ((D.η ((1 + ε) ^ c.1) * nuZ (zz D.ζ D.x) x.2.1 * D.b x.2.2 : ℝ) : ℂ) *
    ee ((j₀ / q : ℝ) * ((aProd x.1 : ℝ) * (((x.2.1 * x.2.2 : ℕ) : ℝ) + 2))) *
    ee (2 * β * (D.Y * (1 + ε) ^ c.1))

/-- O termo principal da célula `c`. -/
noncomputable def Main (ε β M N : ℝ) (j₀ : ℤ) (q : ℕ) (θ : ℝ) (c : ℕ × ℕ × ℕ) : ℂ :=
  ∑ x ∈ (D.Gs ×ˢ D.caixa).filter (fun x => D.chave ε M N x = c), ∑ y ∈ D.Gs ×ˢ D.caixa,
    D.Wuc ε β j₀ q c x * D.Wv θ β y.1 y.2 *
      Phi (β * D.Y) ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) *
        ((M * N) * (Real.log (D.uval x.1 x.2) - Real.log (D.uval y.1 y.2))))

end Dados

/-! ## 3. Cotas dos pesos -/

theorem norm_peso_le (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) (g : D.J → ℕ) (P : ℕ × ℕ) : ‖(D.peso g P : ℂ)‖ ≤ Lc := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold Dados.peso
  rw [abs_mul, abs_mul, abs_of_nonneg (hη0 _)]
  have h1 := hη1 ((aProd g : ℝ) / D.Y)
  have h2 := abs_nuZ_le (zz D.ζ D.x) P.1
  have h3 := hb P.2
  have hL : 0 ≤ Lc := le_trans (abs_nonneg _) (hb 0)
  calc D.η ((aProd g : ℝ) / D.Y) * |nuZ (zz D.ζ D.x) P.1| * |D.b P.2| ≤ 1 * 1 * Lc := by
        gcongr
    _ = Lc := by ring

theorem norm_Wv_le (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) (θ β : ℝ) (f : D.J → ℕ) (P' : ℕ × ℕ) : ‖D.Wv θ β f P'‖ ≤ Lc := by
  unfold Dados.Wv; rw [norm_mul, norm_ee, mul_one]; exact norm_peso_le D hη0 hη1 hb f P'

theorem norm_Wuc_le (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) (ε β : ℝ) (j₀ : ℤ) (q : ℕ) (c : ℕ × ℕ × ℕ)
    (x : (D.J → ℕ) × (ℕ × ℕ)) : ‖D.Wuc ε β j₀ q c x‖ ≤ Lc := by
  unfold Dados.Wuc
  rw [norm_mul, norm_mul, norm_ee, norm_ee, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg (hη0 _)]
  have h1 := hη1 ((1 + ε) ^ c.1)
  have h2 := abs_nuZ_le (zz D.ζ D.x) x.2.1
  have h3 := hb x.2.2
  calc D.η ((1 + ε) ^ c.1) * |nuZ (zz D.ζ D.x) x.2.1| * |D.b x.2.2| ≤ 1 * 1 * Lc := by
        gcongr
    _ = Lc := by ring

end H1Lichtman

#print axioms H1Lichtman.aprox_linear
#print axioms H1Lichtman.nucleo_fora
#print axioms H1Lichtman.norm_Wuc_le
