/-
# O vetor f de (9.8) só depende de v = (x, y)   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Este arquivo: o fato de Lichtman após (9.8)
  (arXiv 2611.28392): se f(v, c) ≠ 0 então x/c é z-áspero, logo c contém cada primo ativo de x
  exatamente uma vez, e f(v, c) = f(v). Com isso o Lema 9.5 (H13Hermitiano) vale para o vetor f
  verdadeiro.

DEFINIÇÕES (O : DadosOp)
  Ffib Dd v = f(s) para um estado s acima de v (0 se não há estado acima de v).

O QUE ESTÁ PROVADO
  * `imagem_contida` : se x/∏t é z-áspero e ∏t' | x, então cada primo de t' i está em t i.
  * `prodTup_unico`  : nesse caso ∏t' = ∏t.
  * `fv_constante`   : dois estados acima do mesmo v têm o mesmo f.
  * `fv_eq_Ffib`, `norm_Ffib_le` : f(s) = Ffib(v), |Ffib| ≤ Bb.
  * `lema95_f` : (9.23) para o vetor f de (9.8) e A = GTG.

HIPÓTESES (não provadas aqui)
  * `HipSup O` (primos ativos ≤ z, intervalos disjuntos) e |b| ≤ Bb: condições de tamanho.

DE ONDE VÊM AS HIPÓTESES
  * são as de Lichtman (3.1) e (6.1).
-/
import H13Hermitiano
import Mathlib.Tactic

open Finset Matrix

open scoped InnerProductSpace

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- Se `x = ∏t · m` com `m` `z`-áspero e `∏t' | x`, cada primo de `t' i` é um primo de `t i`. -/
theorem imagem_contida (HS : O.HipSup) {n : ℕ} {t t' : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n)
    (ht' : t' ∈ O.Tup n) {x : ℕ} (hdx : prodTup t ∣ x) (hdx' : prodTup t' ∣ x)
    (hasp : aspero (zz O.ζ O.x) (x / prodTup t)) (i : O.J) :
    Finset.univ.image (t' i) ⊆ Finset.univ.image (t i) := by
  intro p hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
  have hpP : t' i j ∈ Pint O.α O.x i := (mem_Tup.mp ht' i).1 j
  have hpr := prime_of_mem_Pint hpP
  have hdvd : t' i j ∣ x := by
    refine Dvd.dvd.trans ?_ hdx'
    unfold prodTup
    exact (Finset.dvd_prod_of_mem (t' i) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ l, t' i l) (Finset.mem_univ i))
  have hx : x = prodTup t * (x / prodTup t) := (Nat.mul_div_cancel' hdx).symm
  have hnm : ¬ t' i j ∣ x / prodTup t := by
    intro h
    have hz := hasp.2 (t' i j) (Nat.mem_primeFactors.mpr ⟨hpr, h, hasp.1⟩)
    have hle := HS.hPz i i.2 (t' i j) hpP
    linarith
  have hdt : t' i j ∣ prodTup t := by
    rw [hx] at hdvd
    exact ((Nat.Prime.dvd_mul hpr).mp hdvd).resolve_right hnm
  unfold prodTup at hdt
  obtain ⟨i', -, hi'⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hpr) _).mp hdt
  obtain ⟨j', -, hj'⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hpr) _).mp hi'
  have hpP' : t i' j' ∈ Pint O.α O.x i' := (mem_Tup.mp ht i').1 j'
  have heq : t' i j = t i' j' :=
    (Nat.prime_dvd_prime_iff_eq hpr (prime_of_mem_Pint hpP')).mp hj'
  have hii : i' = i := by
    by_contra hne
    have hne' : (i' : ℕ) ≠ (i : ℕ) := fun h => hne (Subtype.ext h)
    have hdisj := Pint_disjoint (α := O.α) HS.hx (HS.hJ1 i' i'.2) (HS.hJ1 i i.2) hne'
    exact Finset.disjoint_left.mp hdisj hpP' (heq ▸ hpP)
  subst hii
  exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, heq.symm⟩

theorem prod_fin_image {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∏ j, f j = ∏ p ∈ Finset.univ.image f, p := by
  rw [Finset.prod_image (fun a _ b _ h => hf h)]

/-- **O produto ativo é único**: `∏t' = ∏t`. -/
theorem prodTup_unico (HS : O.HipSup) {n : ℕ} {t t' : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n)
    (ht' : t' ∈ O.Tup n) {x : ℕ} (hdx : prodTup t ∣ x) (hdx' : prodTup t' ∣ x)
    (hasp : aspero (zz O.ζ O.x) (x / prodTup t)) : prodTup t' = prodTup t := by
  have himg : ∀ i, Finset.univ.image (t' i) = Finset.univ.image (t i) := by
    intro i
    refine Finset.eq_of_subset_of_card_le (imagem_contida HS ht ht' hdx hdx' hasp i) ?_
    rw [Finset.card_image_of_injective _ (mem_Tup.mp ht i).2,
      Finset.card_image_of_injective _ (mem_Tup.mp ht' i).2]
  unfold prodTup
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_fin_image _ (mem_Tup.mp ht' i).2, prod_fin_image _ (mem_Tup.mp ht i).2, himg i]

/-- **Lichtman após (9.8)**: `f(v, c) = f(v)`. -/
theorem fv_constante (HS : O.HipSup) {Dd : ℝ} {s s' : O.Est} (hs : s ∈ O.estados Dd)
    (hs' : s' ∈ O.estados Dd) (hv : s.1 = s'.1) : O.fv s = O.fv s' := by
  obtain ⟨-, hts, hdvs⟩ := mem_estados.mp hs
  obtain ⟨-, hts', hdvs'⟩ := mem_estados.mp hs'
  have key : ∀ {a b : O.Est}, a ∈ O.estados Dd → b ∈ O.estados Dd → a.1 = b.1 → O.fv a ≠ 0 →
      O.fv a = O.fv b := by
    intro a b ha hb hab hfa
    obtain ⟨-, hta, hdva⟩ := mem_estados.mp ha
    obtain ⟨-, htb, hdvb⟩ := mem_estados.mp hb
    have hcond : a.1.1 / prodTup a.2 ∈ Finset.Ioc O.u₁ O.v₁ ∧ a.1.2 ∈ Finset.Ioc O.u₂ O.v₂ := by
      by_contra h; apply hfa; unfold fv; rw [if_neg h]
    have hnu : nuZ (zz O.ζ O.x) (a.1.1 / prodTup a.2) ≠ 0 := by
      intro h0; apply hfa; unfold fv; rw [if_pos hcond, h0, zero_mul]
    have hasp := DadosOp.aspero_de_nuZ hnu
    have hdvb' : prodTup b.2 ∣ a.1.1 := by rw [hab]; exact hdvb
    have hp := prodTup_unico HS hta htb hdva hdvb' hasp
    unfold fv
    rw [← hab, hp]
  by_cases hf : O.fv s = 0
  · by_cases hf' : O.fv s' = 0
    · rw [hf, hf']
    · exact (key hs' hs hv.symm hf').symm
  · exact key hs hs' hv hf

variable (O)

open Classical in
/-- `f(v)`: o valor de `f` num estado acima de `v`. -/
noncomputable def Ffib (Dd : ℝ) (v : ℕ × ℕ) : ℂ :=
  if h : ∃ s : O.estados Dd, s.1.1 = v then (O.fv (Classical.choose h).1 : ℂ) else 0

variable {O}

theorem fv_eq_Ffib (HS : O.HipSup) (Dd : ℝ) (s : O.estados Dd) :
    (O.fv s.1 : ℂ) = O.Ffib Dd (O.piV Dd s) := by
  unfold Ffib piV
  have h : ∃ s' : O.estados Dd, s'.1.1 = s.1.1 := ⟨s, rfl⟩
  rw [dif_pos h]
  have hc := Classical.choose_spec h
  rw [fv_constante HS s.2 (Classical.choose h).2 hc.symm]

theorem norm_Ffib_le {Bb : ℝ} (hBb : 0 ≤ Bb) (hb : ∀ n, |O.b n| ≤ Bb) (Dd : ℝ) (v : ℕ × ℕ) :
    ‖O.Ffib Dd v‖ ≤ Bb := by
  unfold Ffib
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs]
    unfold fv
    split_ifs
    · rw [abs_mul]
      calc |nuZ (zz O.ζ O.x) _| * |O.b _| ≤ 1 * Bb :=
            mul_le_mul (abs_nuZ_le _ _) (hb _) (abs_nonneg _) zero_le_one
        _ = Bb := one_mul _
    · simpa using hBb
  · simpa using hBb

/-- **Lema 9.5 para o vetor f de (9.8) e A = GTG.** -/
theorem lema95_f (HS : O.HipSup) (bom : O.Est → Prop) (Dd : ℝ) (hY : 0 < O.Y)
    (hX : 0 < Dd * O.Y * O.M) {Bb : ℝ} (hBb : 0 ≤ Bb) (hb : ∀ n, |O.b n| ≤ Bb) {R : ℕ}
    (hR : 1 ≤ R) :
    ‖⟪WithLp.toLp 2 (fun s : O.estados Dd => (O.fv s.1 : ℂ)),
        Matrix.toEuclideanCLM (n := O.estados Dd) (𝕜 := ℂ) (O.Amat bom Dd)
          (WithLp.toLp 2 (fun s : O.estados Dd => (O.fv s.1 : ℂ)))⟫_ℂ‖
      ≤ ‖(WithLp.toLp 2 (fun s : O.estados Dd => (O.fv s.1 : ℂ)) : EuclideanSpace ℂ _)‖ ^
          (2 - 1 / (R : ℝ)) *
        (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
          TRsoma (O.piV Dd) (O.Amat bom Dd) R) ^ (1 / (2 * (R : ℝ))) := by
  have hf : (WithLp.toLp 2 (fun s : O.estados Dd => (O.fv s.1 : ℂ)) : EuclideanSpace ℂ _)
      = fV (O.piV Dd) (O.Ffib Dd) := by
    unfold fV
    congr 1
    funext s
    exact fv_eq_Ffib HS Dd s
  rw [hf]
  exact lema95_estados bom Dd hY hX (O.Ffib Dd) (norm_Ffib_le hBb hb Dd) hR

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.prodTup_unico
#print axioms H1Lichtman.DadosOp.fv_constante
#print axioms H1Lichtman.DadosOp.lema95_f
