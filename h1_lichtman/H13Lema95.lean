/-
# O Lema 9.5 de Lichtman: interpolação pela contagem dos extremos   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Este arquivo: o Lema 9.5 de Lichtman (arXiv 2611.28392)
  em forma abstrata. Para uma matriz hermitiana A nos estados cujas entradas não nulas ligam vetores
  v = (x, y) com |det| ≤ K₀, e um vetor f que só depende de v,
     |⟨f, A f⟩| ≤ ‖f‖^{2−1/R}·(F²·17(2K+1)·T_R)^{1/(2R)},   K = ⌈512·R·K₀⌉,
  com T_R = Σ_v ‖A^R u_v‖² ((9.22): ‖A^R u_v‖² = ⟨u_v, A^{2R} u_v⟩).

DEFINIÇÕES
  sig v = y/x.  CaixaV π X₁: todo estado s tem π s = (x, y) com X₁ ≤ x ≤ 16X₁ e mdc(x, y) = 1
  (a caixa B* de (9.7), X₁ = D·Y·M).
  uV π v = indicador dos estados acima de v;  fV π F = (s ↦ F(π s));
  TRsoma π A R = Σ_{v} ‖T^R u_v‖²,  T = A como operador no espaço euclidiano.

O QUE ESTÁ PROVADO
  * `sig_sub` : σ(w) − σ(v) = det(v, w)/(x_v x_w).
  * `caminho` : se A(s,t) ≠ 0 ⟹ |det(π s, π t)| ≤ K₀, então (A^n)(s,t) ≠ 0 ⟹
        |σ(π s) − σ(π t)| ≤ n·K₀/X₁²   (Lichtman, prova do Lema 9.5).
  * `det_de_sig` : |σ(π s) − σ(π t)| ≤ B ⟹ |det(π s, π t)| ≤ (16X₁)²·B.
  * `conta_det` : para v primitivo com x ≥ X₁, #{w na caixa : |det(v, w)| ≤ K} ≤ 17(2K+1)
        (para det fixo, w é determinado por x_w mod x_v).
  * `holder_auto` : T autoadjunto ⟹ ‖⟨f, T f⟩‖ ≤ ‖f‖^{2−1/R}·‖T^R f‖^{1/R}  (via `holder_adjunto`).
  * `lema95` : a desigualdade (9.23).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * na aplicação, A = GTG (H13Estados), K₀ = 18·D·Y (|det/d| < 9Y pelo corte ψ₁ e d < 2D).
-/
import H13Operadores
import H13Estados
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

open Finset Matrix

open scoped InnerProductSpace

namespace H1Lichtman

/-! ## 1. A inclinação σ = y/x -/

/-- `σ(v) = y/x`. -/
noncomputable def sig (v : ℕ × ℕ) : ℝ := (v.2 : ℝ) / v.1

theorem sig_sub {v w : ℕ × ℕ} (hv : 0 < v.1) (hw : 0 < w.1) :
    sig w - sig v = (detN v w : ℝ) / ((v.1 : ℝ) * w.1) := by
  unfold sig detN
  have h1 : (v.1 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have h2 : (w.1 : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  push_cast
  field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A caixa `B*` de (9.7): `X₁ ≤ x ≤ 16X₁` e `v` primitivo. -/
structure CaixaV (π : ι → ℕ × ℕ) (X₁ : ℝ) : Prop where
  pos : 0 < X₁
  lo : ∀ s, X₁ ≤ ((π s).1 : ℝ)
  hi : ∀ s, ((π s).1 : ℝ) ≤ 16 * X₁
  prim : ∀ s, Nat.Coprime (π s).1 (π s).2

theorem CaixaV.x_pos {π : ι → ℕ × ℕ} {X₁ : ℝ} (h : CaixaV π X₁) (s : ι) : 0 < (π s).1 :=
  Nat.cast_pos.mp (lt_of_lt_of_le h.pos (h.lo s))

theorem sig_passo {π : ι → ℕ × ℕ} {X₁ K₀ : ℝ} (hC : CaixaV π X₁) {s t : ι}
    (h : |(detN (π s) (π t) : ℝ)| ≤ K₀) : |sig (π s) - sig (π t)| ≤ K₀ / X₁ ^ 2 := by
  have hs := hC.x_pos s
  have ht := hC.x_pos t
  rw [abs_sub_comm, sig_sub hs ht, abs_div]
  have hxs := hC.lo s
  have hxt := hC.lo t
  have hX := hC.pos
  have hprod : X₁ ^ 2 ≤ |((π s).1 : ℝ) * (π t).1| := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hK0 : 0 ≤ K₀ := (abs_nonneg _).trans h
  calc |(detN (π s) (π t) : ℝ)| / |((π s).1 : ℝ) * (π t).1|
      ≤ K₀ / |((π s).1 : ℝ) * (π t).1| := div_le_div_of_nonneg_right h (abs_nonneg _)
    _ ≤ K₀ / X₁ ^ 2 := div_le_div_of_nonneg_left hK0 (by positivity) hprod

/-- **Um caminho de comprimento n move σ por no máximo n·K₀/X₁².** -/
theorem caminho {π : ι → ℕ × ℕ} {X₁ K₀ : ℝ} (hC : CaixaV π X₁) (A : Matrix ι ι ℂ)
    (hA : ∀ s t, A s t ≠ 0 → |(detN (π s) (π t) : ℝ)| ≤ K₀) :
    ∀ n : ℕ, ∀ s t, (A ^ n) s t ≠ 0 → |sig (π s) - sig (π t)| ≤ n * (K₀ / X₁ ^ 2) := by
  intro n
  induction n with
  | zero =>
    intro s t h
    rw [pow_zero] at h
    by_cases hst : s = t
    · rw [hst, sub_self, abs_zero]; simp
    · exact absurd (Matrix.one_apply_ne hst) h
  | succ n ih =>
    intro s t h
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : (A ^ n) s u ≠ 0 := left_ne_zero_of_mul hu
    have h2 : A u t ≠ 0 := right_ne_zero_of_mul hu
    have e1 := ih s u h1
    have e2 := sig_passo hC (hA u t h2)
    calc |sig (π s) - sig (π t)| ≤ |sig (π s) - sig (π u)| + |sig (π u) - sig (π t)| :=
          abs_sub_le _ _ _
      _ ≤ n * (K₀ / X₁ ^ 2) + K₀ / X₁ ^ 2 := add_le_add e1 e2
      _ = ((n + 1 : ℕ) : ℝ) * (K₀ / X₁ ^ 2) := by push_cast; ring

theorem det_de_sig {π : ι → ℕ × ℕ} {X₁ : ℝ} (hC : CaixaV π X₁) {s t : ι} {B : ℝ}
    (h : |sig (π s) - sig (π t)| ≤ B) : |(detN (π s) (π t) : ℝ)| ≤ (16 * X₁) ^ 2 * B := by
  have hs := hC.x_pos s
  have ht := hC.x_pos t
  have e := sig_sub hs ht
  have hxs : (0 : ℝ) < (π s).1 := Nat.cast_pos.mpr hs
  have hxt : (0 : ℝ) < (π t).1 := Nat.cast_pos.mpr ht
  have hx : (0 : ℝ) < ((π s).1 : ℝ) * (π t).1 := mul_pos hxs hxt
  have hdet : (detN (π s) (π t) : ℝ) = (sig (π t) - sig (π s)) * (((π s).1 : ℝ) * (π t).1) := by
    rw [e]; field_simp
  rw [hdet, abs_mul, abs_sub_comm, abs_of_pos hx]
  have hB : 0 ≤ B := (abs_nonneg _).trans h
  have h16 : ((π s).1 : ℝ) * (π t).1 ≤ (16 * X₁) ^ 2 := by
    have := hC.hi s
    have := hC.hi t
    nlinarith
  calc |sig (π s) - sig (π t)| * (((π s).1 : ℝ) * (π t).1) ≤ B * (16 * X₁) ^ 2 :=
        mul_le_mul h h16 hx.le hB
    _ = (16 * X₁) ^ 2 * B := by ring

/-! ## 2. Contagem dos extremos -/

/-- **Para v primitivo, poucos w na caixa têm |det(v, w)| ≤ K.** -/
theorem conta_det (V : Finset (ℕ × ℕ)) {X₁ : ℝ} (hX : 0 < X₁)
    (hV : ∀ w ∈ V, X₁ ≤ (w.1 : ℝ) ∧ (w.1 : ℝ) ≤ 16 * X₁)
    {v : ℕ × ℕ} (hv1 : X₁ ≤ (v.1 : ℝ)) (hvp : Nat.Coprime v.1 v.2) (K : ℕ) :
    (V.filter (fun w => |detN v w| ≤ K)).card ≤ (2 * K + 1) * 17 := by
  have hv0 : 0 < v.1 := Nat.cast_pos.mp (lt_of_lt_of_le hX hv1)
  let g : ℕ × ℕ → ℤ × ℕ := fun w => (detN v w, w.1 / v.1)
  have hmaps : ∀ w ∈ V.filter (fun w => |detN v w| ≤ K),
      g w ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range 17 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    refine ⟨abs_le.mp hw.2, ?_⟩
    have hw16 : (w.1 : ℝ) ≤ 16 * v.1 := (hV w hw.1).2.trans (by linarith)
    have hw16' : w.1 ≤ 16 * v.1 := by exact_mod_cast hw16
    have : w.1 / v.1 ≤ 16 := (Nat.div_le_iff_le_mul_add_pred hv0).mpr (by omega)
    show w.1 / v.1 < 17
    omega
  have hinj : Set.InjOn g (V.filter (fun w => |detN v w| ≤ K) : Set (ℕ × ℕ)) := by
    intro w₁ _ w₂ _ h
    have hd : detN v w₁ = detN v w₂ := congrArg Prod.fst h
    have hq : w₁.1 / v.1 = w₂.1 / v.1 := congrArg Prod.snd h
    unfold detN at hd
    have hdiv : (v.1 : ℤ) ∣ (v.2 : ℤ) * ((w₁.1 : ℤ) - w₂.1) :=
      ⟨(w₁.2 : ℤ) - w₂.2, by linarith⟩
    have hcop : IsCoprime (v.1 : ℤ) (v.2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hvp
    have hdiv2 : (v.1 : ℤ) ∣ ((w₁.1 : ℤ) - w₂.1) := hcop.dvd_of_dvd_mul_left hdiv
    have hlt : |(w₁.1 : ℤ) - w₂.1| < v.1 := by
      have e1 := Nat.div_add_mod w₁.1 v.1
      have e2 := Nat.div_add_mod w₂.1 v.1
      have m1 := Nat.mod_lt w₁.1 hv0
      have m2 := Nat.mod_lt w₂.1 hv0
      rw [hq] at e1
      rw [abs_lt]
      constructor <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd hdiv2 hlt
    have hx : w₁.1 = w₂.1 := by omega
    have hy : w₁.2 = w₂.2 := by
      have h' : (v.1 : ℤ) * ((w₁.2 : ℤ) - w₂.2) = 0 := by
        rw [hx] at hd; linarith
      have hv0' : (v.1 : ℤ) ≠ 0 := by exact_mod_cast hv0.ne'
      have := (mul_eq_zero.mp h').resolve_left hv0'
      omega
    exact Prod.ext hx hy
  calc (V.filter (fun w => |detN v w| ≤ K)).card
      ≤ (Finset.Icc (-(K : ℤ)) K ×ˢ Finset.range 17).card :=
        Finset.card_le_card_of_injOn g (fun w hw => hmaps w hw) hinj
    _ = (2 * K + 1) * 17 := by
        rw [Finset.card_product, Int.card_Icc, Finset.card_range]
        omega

/-! ## 3. Hölder para um operador autoadjunto -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem sq_rpow_comm {a : ℝ} (ha : 0 ≤ a) (e : ℝ) : (a ^ 2) ^ e = (a ^ e) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_mul ha]
  ring_nf

/-- **Hölder ((4.65) de LWW) para T autoadjunto.** -/
theorem holder_auto (T : E →L[ℂ] E) (hT : ContinuousLinearMap.adjoint T = T) (f : E) {R : ℕ}
    (hR : 1 ≤ R) :
    ‖⟪f, T f⟫_ℂ‖ ≤ ‖f‖ ^ (2 - 1 / (R : ℝ)) * ‖(T ^ R) f‖ ^ (1 / (R : ℝ)) := by
  have hH := holder_adjunto T f hR
  have hm : momento T f R = ‖(T ^ R) f‖ ^ 2 := by
    unfold momento
    rw [hT]
    have e1 : (T ∘L T) ^ R = T ^ R * T ^ R := by
      rw [show (T ∘L T) = T * T from rfl, ← pow_two, ← pow_mul, two_mul, pow_add]
    have hadj : ContinuousLinearMap.adjoint (T ^ R) = T ^ R := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint, hT]
    rw [e1, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left, hadj,
      inner_self_eq_norm_sq]
  rw [hT, hm] at hH
  have ha := norm_nonneg f
  have hb := norm_nonneg ((T ^ R) f)
  have hc := norm_nonneg (T f)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set e₁ : ℝ := ((R : ℝ) - 1) / R
  set e₂ : ℝ := 1 / (R : ℝ)
  -- ‖T f‖ ≤ ‖f‖^{e₁}·‖T^R f‖^{e₂}
  have hTf : ‖T f‖ ≤ ‖f‖ ^ e₁ * ‖(T ^ R) f‖ ^ e₂ := by
    have hrhs : 0 ≤ ‖f‖ ^ e₁ * ‖(T ^ R) f‖ ^ e₂ :=
      mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
    rw [sq_rpow_comm ha, sq_rpow_comm hb, ← mul_pow] at hH
    exact (pow_le_pow_iff_left₀ hc hrhs two_ne_zero).mp hH
  calc ‖⟪f, T f⟫_ℂ‖ ≤ ‖f‖ * ‖T f‖ := norm_inner_le_norm f (T f)
    _ ≤ ‖f‖ * (‖f‖ ^ e₁ * ‖(T ^ R) f‖ ^ e₂) := mul_le_mul_of_nonneg_left hTf ha
    _ = ‖f‖ ^ (2 - 1 / (R : ℝ)) * ‖(T ^ R) f‖ ^ (1 / (R : ℝ)) := by
        rcases ha.eq_or_lt with h0 | hpos
        · rw [← h0]
          have h2 : (2 : ℝ) - 1 / R ≠ 0 := by
            have : 1 / (R : ℝ) ≤ 1 := by
              rw [div_le_one hR0]; exact_mod_cast hR
            linarith
          rw [Real.zero_rpow h2]; ring
        · have hexp : (2 : ℝ) - 1 / R = 1 + e₁ := by
            simp only [e₁]
            first | (field_simp; ring) | field_simp | ring
          have e3 : ‖f‖ * ‖f‖ ^ e₁ = ‖f‖ ^ (2 - 1 / (R : ℝ)) := by
            rw [hexp, Real.rpow_add hpos, Real.rpow_one]
          rw [← mul_assoc, e3]

/-! ## 4. O Lema 9.5 -/

variable (π : ι → ℕ × ℕ)

/-- O indicador dos estados acima de `v`. -/
noncomputable def uV (v : ℕ × ℕ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun s => if π s = v then (1 : ℂ) else 0)

/-- O vetor `f(s) = F(π s)`. -/
noncomputable def fV (F : ℕ × ℕ → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun s => F (π s))

/-- `T_R = Σ_v ‖A^R u_v‖²` ((9.22)). -/
noncomputable def TRsoma (A : Matrix ι ι ℂ) (R : ℕ) : ℝ :=
  ∑ v ∈ Finset.univ.image π, ‖((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) ^ R) (uV π v)‖ ^ 2

variable {π}

theorem fV_eq_soma (F : ℕ × ℕ → ℂ) :
    fV π F = ∑ v ∈ Finset.univ.image π, F v • uV π v := by
  unfold fV uV
  ext s
  simp [Finset.sum_apply]

theorem adj_T (A : Matrix ι ι ℂ) (hA : star A = A) :
    ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A)
      = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hA]

theorem inner_pot_auto (T : E →L[ℂ] E) (hT : ContinuousLinearMap.adjoint T = T) (R : ℕ) (x y : E) :
    ⟪(T ^ R) x, (T ^ R) y⟫_ℂ = ⟪x, (T ^ (2 * R)) y⟫_ℂ := by
  have hadj : ContinuousLinearMap.adjoint (T ^ R) = T ^ R := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint, hT]
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj, ← ContinuousLinearMap.mul_apply, ← pow_add,
    ← two_mul]

theorem inner_uV_zero (A : Matrix ι ι ℂ) (n : ℕ) {v w : ℕ × ℕ}
    (h : ∀ s t, π s = v → π t = w → (A ^ n) s t = 0) :
    ⟪uV π v, ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) ^ n) (uV π w)⟫_ℂ = 0 := by
  rw [← map_pow]
  unfold uV
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
  unfold dotProduct
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : π s = v
  · have : (A ^ n *ᵥ fun t => if π t = w then (1 : ℂ) else 0) s = 0 := by
      unfold mulVec dotProduct
      refine Finset.sum_eq_zero fun t _ => ?_
      show (A ^ n) s t * (if π t = w then (1 : ℂ) else 0) = 0
      by_cases ht : π t = w
      · rw [h s t hs ht, zero_mul]
      · rw [if_neg ht, mul_zero]
    rw [this, zero_mul]
  · simp [hs]

/-- Soma sobre pares vizinhos (relação simétrica com no máximo `C` vizinhos). -/
theorem soma_vizinhos (Vs : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) (adj : ℕ × ℕ → ℕ × ℕ → Prop)
    [DecidableRel adj] (hsym : ∀ v w, adj v w ↔ adj w v) (C : ℕ) (ha : ∀ v, 0 ≤ a v)
    (hC : ∀ v ∈ Vs, (Vs.filter (adj v)).card ≤ C) :
    ∑ v ∈ Vs, ∑ w ∈ Vs, (if adj v w then (a v + a w) / 2 else 0) ≤ C * ∑ v ∈ Vs, a v := by
  have e0 : ∀ v w, (if adj v w then (a v + a w) / 2 else 0)
      = ((if adj v w then a v else 0) + (if adj v w then a w else 0)) / 2 := by
    intro v w; split_ifs <;> ring
  simp_rw [e0]
  have e1 : ∑ v ∈ Vs, ∑ w ∈ Vs, (if adj v w then a v else 0)
      = ∑ v ∈ Vs, a v * (Vs.filter (adj v)).card := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have e2 : ∑ v ∈ Vs, ∑ w ∈ Vs, (if adj v w then a w else 0)
      = ∑ w ∈ Vs, a w * (Vs.filter (adj w)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hf : Vs.filter (fun v => adj v w) = Vs.filter (adj w) :=
      Finset.filter_congr fun v _ => hsym v w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hf]
  have hle : ∑ v ∈ Vs, a v * (Vs.filter (adj v)).card ≤ ∑ v ∈ Vs, a v * C :=
    Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast hC v hv) (ha v)
  calc ∑ v ∈ Vs, ∑ w ∈ Vs, ((if adj v w then a v else 0) + (if adj v w then a w else 0)) / 2
      = (∑ v ∈ Vs, ∑ w ∈ Vs, (if adj v w then a v else 0)
          + ∑ v ∈ Vs, ∑ w ∈ Vs, (if adj v w then a w else 0)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (∑ v ∈ Vs, a v * C + ∑ v ∈ Vs, a v * C) / 2 := by
        rw [e1, e2]; linarith
    _ = C * ∑ v ∈ Vs, a v := by rw [← Finset.sum_mul]; ring

/-- **Lema 9.5 de Lichtman** (forma abstrata), a desigualdade (9.23). -/
theorem lema95 (A : Matrix ι ι ℂ) (hA : star A = A) {X₁ K₀ : ℝ} (hC : CaixaV π X₁)
    (hsup : ∀ s t, A s t ≠ 0 → |(detN (π s) (π t) : ℝ)| ≤ K₀)
    (F : ℕ × ℕ → ℂ) {Fm : ℝ} (hF : ∀ v, ‖F v‖ ≤ Fm) {R : ℕ} (hR : 1 ≤ R) :
    ‖⟪fV π F, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (fV π F)⟫_ℂ‖
      ≤ ‖fV π F‖ ^ (2 - 1 / (R : ℝ)) *
        (Fm ^ 2 * (((2 * ⌈512 * (R : ℝ) * K₀⌉₊ + 1) * 17 : ℕ) : ℝ) * TRsoma π A R) ^
          (1 / (2 * (R : ℝ))) := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A with hTdef
  have hT : ContinuousLinearMap.adjoint T = T := adj_T A hA
  have hHol := holder_auto T hT (fV π F) hR
  set K := ⌈512 * (R : ℝ) * K₀⌉₊ with hKdef
  set Vs := Finset.univ.image π with hVs
  set W : ℕ × ℕ → EuclideanSpace ℂ ι := fun v => (T ^ R) (uV π v) with hW
  have hFm : 0 ≤ Fm := (norm_nonneg _).trans (hF (0, 0))
  have hTRf : (T ^ R) (fV π F) = ∑ v ∈ Vs, F v • W v := by
    rw [fV_eq_soma, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ContinuousLinearMap.map_smul]
  -- pares não vizinhos são ortogonais
  have horth : ∀ v w, ¬ |detN v w| ≤ (K : ℤ) → ⟪W v, W w⟫_ℂ = 0 := by
    intro v w hvw
    simp only [hW]
    rw [inner_pot_auto T hT R, hTdef]
    apply inner_uV_zero A (2 * R)
    intro s t hs ht
    by_contra hne
    have h1 := caminho hC A hsup (2 * R) s t hne
    have h2 := det_de_sig hC h1
    rw [hs, ht] at h2
    have hX := hC.pos
    have e : (16 * X₁) ^ 2 * (((2 * R : ℕ) : ℝ) * (K₀ / X₁ ^ 2)) = 512 * R * K₀ := by
      push_cast; field_simp; ring
    have hK : 512 * (R : ℝ) * K₀ ≤ K := Nat.le_ceil _
    apply hvw
    have : |(detN v w : ℝ)| ≤ K := by linarith
    exact_mod_cast this
  -- a cota de ‖T^R f‖²
  have hbound : ‖(T ^ R) (fV π F)‖ ^ 2
      ≤ Fm ^ 2 * (((2 * K + 1) * 17 : ℕ) : ℝ) * TRsoma π A R := by
    rw [hTRf]
    have hexp : ‖∑ v ∈ Vs, F v • W v‖ ^ 2
        = RCLike.re (∑ v ∈ Vs, ∑ w ∈ Vs, (starRingEnd ℂ) (F v) * F w * ⟪W v, W w⟫_ℂ) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [inner_smul_left, inner_smul_right]
      ring
    rw [hexp]
    have hterm : ∀ v w, ‖(starRingEnd ℂ) (F v) * F w * ⟪W v, W w⟫_ℂ‖
        ≤ Fm ^ 2 * (if |detN v w| ≤ (K : ℤ) then (‖W v‖ ^ 2 + ‖W w‖ ^ 2) / 2 else 0) := by
      intro v w
      by_cases hadj : |detN v w| ≤ (K : ℤ)
      · rw [if_pos hadj, norm_mul, norm_mul, RCLike.norm_conj]
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (W v) (W w)
        have hamgm : ‖W v‖ * ‖W w‖ ≤ (‖W v‖ ^ 2 + ‖W w‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖W v‖ - ‖W w‖)]
        have hFF : ‖F v‖ * ‖F w‖ ≤ Fm ^ 2 := by
          rw [sq]; exact mul_le_mul (hF v) (hF w) (norm_nonneg _) hFm
        calc ‖F v‖ * ‖F w‖ * ‖⟪W v, W w⟫_ℂ‖
            ≤ Fm ^ 2 * ((‖W v‖ ^ 2 + ‖W w‖ ^ 2) / 2) :=
              mul_le_mul hFF (hcs.trans hamgm) (norm_nonneg _) (sq_nonneg _)
          _ = _ := rfl
      · rw [if_neg hadj, horth v w hadj, mul_zero, norm_zero, mul_zero]
    have hviz := soma_vizinhos Vs (fun v => ‖W v‖ ^ 2) (fun v w => |detN v w| ≤ (K : ℤ))
      (fun v w => by rw [show detN w v = -detN v w by unfold detN; ring, abs_neg])
      ((2 * K + 1) * 17) (fun v => sq_nonneg _)
      (fun v hv => by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hv
        refine conta_det Vs hC.pos ?_ (hC.lo s) (hC.prim s) K
        intro w hw
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨hC.lo t, hC.hi t⟩)
    calc RCLike.re (∑ v ∈ Vs, ∑ w ∈ Vs, (starRingEnd ℂ) (F v) * F w * ⟪W v, W w⟫_ℂ)
        ≤ ‖∑ v ∈ Vs, ∑ w ∈ Vs, (starRingEnd ℂ) (F v) * F w * ⟪W v, W w⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ∑ v ∈ Vs, ∑ w ∈ Vs, ‖(starRingEnd ℂ) (F v) * F w * ⟪W v, W w⟫_ℂ‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => norm_sum_le _ _)
      _ ≤ ∑ v ∈ Vs, ∑ w ∈ Vs,
            Fm ^ 2 * (if |detN v w| ≤ (K : ℤ) then (‖W v‖ ^ 2 + ‖W w‖ ^ 2) / 2 else 0) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hterm v w
      _ = Fm ^ 2 * ∑ v ∈ Vs, ∑ w ∈ Vs,
            (if |detN v w| ≤ (K : ℤ) then (‖W v‖ ^ 2 + ‖W w‖ ^ 2) / 2 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
      _ ≤ Fm ^ 2 * (((2 * K + 1) * 17 : ℕ) * ∑ v ∈ Vs, ‖W v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hviz (sq_nonneg _)
      _ = Fm ^ 2 * (((2 * K + 1) * 17 : ℕ) : ℝ) * TRsoma π A R := by
          rw [← mul_assoc]
          rfl
  -- conclusão
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (R : ℝ) ≠ 0 := by linarith
  have hroot : ‖(T ^ R) (fV π F)‖ ^ (1 / (R : ℝ))
      = (‖(T ^ R) (fV π F)‖ ^ 2) ^ (1 / (2 * (R : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    field_simp
  calc ‖⟪fV π F, T (fV π F)⟫_ℂ‖
      ≤ ‖fV π F‖ ^ (2 - 1 / (R : ℝ)) * ‖(T ^ R) (fV π F)‖ ^ (1 / (R : ℝ)) := hHol
    _ = ‖fV π F‖ ^ (2 - 1 / (R : ℝ)) * (‖(T ^ R) (fV π F)‖ ^ 2) ^ (1 / (2 * (R : ℝ))) := by
        rw [hroot]
    _ ≤ ‖fV π F‖ ^ (2 - 1 / (R : ℝ)) *
          (Fm ^ 2 * (((2 * K + 1) * 17 : ℕ) : ℝ) * TRsoma π A R) ^ (1 / (2 * (R : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        exact Real.rpow_le_rpow (sq_nonneg _) hbound (by positivity)

end H1Lichtman

#print axioms H1Lichtman.caminho
#print axioms H1Lichtman.conta_det
#print axioms H1Lichtman.holder_auto
#print axioms H1Lichtman.lema95
