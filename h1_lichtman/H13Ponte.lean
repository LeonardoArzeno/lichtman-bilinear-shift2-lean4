/-
# A ponte (9.12) de Lichtman: o pareamento ⟨f, T f⟩ como soma de configurações   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean" e "continue a etapa 1.3". Este arquivo: a primeira
  metade da identidade exata (9.12) de Lichtman (arXiv 2611.28392), no deslocamento 2 e com
  tuplas ordenadas: o pareamento Σ_{s,s'} f(s)·T(s,s')·f(s') é uma soma sobre configurações
  (d, b, a, P, P') dos termos de (9.4), com o peso (D/d)/V.

DEFINIÇÕES (O : DadosOp, ver H13Estados)
  Conf     : configurações c = (dt, g, f, P, P'): dt ∈ Tup nA (os primos auxiliares), g, f ∈ 𝒜
             (o b que sai e o a que chega), P = (m, n), P' = (r, s) na caixa.
  disp c   : g i e f i fora de dt i, e f i ≠ g i.
  vA c     = (∏g·d·m, s),  vB c = (∏f·d·r, n),  d = prodTup dt  (os vetores v, v' de (9.6)).
  termoC Dd c = [disp, Dd ≤ d < 2Dd, vA e vB na caixa B e primitivos]·(Dd/d)/V·pp·H^min,
             onde pp·H^min é o termo de (9.4) (Dados.pp, Dados.hmin).

O QUE ESTÁ PROVADO
  * `termoC_eq` : na configuração c, termoC = f(sA)·termoT(sA, sB)·f(sB), com
        sA = (vA c, ins l g dt), sB = (vB c, ins l f dt).
  * `ponte_l`   : para cada posição l, Σ_{s,s'} f(s)·termoT_l(s, s')·f(s') = Σ_c termoC c.
  * `Pair_eq`   : Pair Dd = Σ_{c ∈ confs} termoC Dd c   (a média sobre as (nA+1)^k posições
        de (9.10) se cancela).

HIPÓTESES (não provadas aqui)
  * nenhuma: as identidades são exatas.

DE ONDE VÊM AS HIPÓTESES
  * —
-/
import H13Estados
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable (O : DadosOp)

/-- As configurações `(dt, g, f, P, P')`. -/
abbrev Conf := (O.J → Fin O.nA → ℕ) × (O.J → ℕ) × (O.J → ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- O conjunto das configurações. -/
noncomputable def confs : Finset O.Conf :=
  O.Tup O.nA ×ˢ Afam O.α O.x O.J ×ˢ Afam O.α O.x O.J ×ˢ O.caixa ×ˢ O.caixa

/-- Disponibilidade: `g i`, `f i` fora de `dt i` e `f i ≠ g i`. -/
def disp (c : O.Conf) : Prop :=
  ∀ i, (∀ j, c.1 i j ≠ c.2.1 i) ∧ (∀ j, c.1 i j ≠ c.2.2.1 i) ∧ c.2.2.1 i ≠ c.2.1 i

/-- O vetor `v = (b·d·m, s)` de (9.6). -/
def vA (c : O.Conf) : ℕ × ℕ := (aProd c.2.1 * prodTup c.1 * c.2.2.2.1.1, c.2.2.2.2.2)

/-- O vetor `v' = (a·d·r, n)` de (9.6). -/
def vB (c : O.Conf) : ℕ × ℕ := (aProd c.2.2.1 * prodTup c.1 * c.2.2.2.2.1, c.2.2.2.1.2)

/-- A condição de uma configuração na escala `Dd`. -/
def condC (Dd : ℝ) (c : O.Conf) : Prop :=
  O.disp c ∧ Dd ≤ (prodTup c.1 : ℝ) ∧ (prodTup c.1 : ℝ) < 2 * Dd ∧
    O.condEst Dd (O.vA c) ∧ O.condEst Dd (O.vB c)

open Classical in
/-- O termo de uma configuração. -/
noncomputable def termoC (Dd : ℝ) (c : O.Conf) : ℂ :=
  if O.condC Dd c then
    ((Dd / prodTup c.1 / O.V : ℝ) : ℂ) * O.pp c.2.2.1 c.2.1 c.2.2.2.1 c.2.2.2.2 *
      O.hmin c.2.2.1 c.2.1 c.2.2.2.1 c.2.2.2.2
  else 0

/-- Os dois estados de uma configuração, na posição `l`. -/
def sA (l : O.J → Fin (O.nA + 1)) (c : O.Conf) : O.Est := (O.vA c, ins l c.2.1 c.1)

def sB (l : O.J → Fin (O.nA + 1)) (c : O.Conf) : O.Est := (O.vB c, ins l c.2.2.1 c.1)

variable {O}

theorem mem_confs {c : O.Conf} :
    c ∈ O.confs ↔ c.1 ∈ O.Tup O.nA ∧ c.2.1 ∈ Afam O.α O.x O.J ∧ c.2.2.1 ∈ Afam O.α O.x O.J ∧
      c.2.2.2.1 ∈ O.caixa ∧ c.2.2.2.2 ∈ O.caixa := by
  unfold confs
  simp only [Finset.mem_product]

theorem mem_caixa {P : ℕ × ℕ} :
    P ∈ O.caixa ↔ P.1 ∈ Finset.Ioc O.u₁ O.v₁ ∧ P.2 ∈ Finset.Ioc O.u₂ O.v₂ := by
  unfold Dados.caixa; rw [Finset.mem_product]

/-- `f(sA) = ν(m)·b(s)`. -/
theorem fv_sA (l : O.J → Fin (O.nA + 1)) {c : O.Conf} (hc : c ∈ O.confs) :
    O.fv (O.sA l c) = nuZ (zz O.ζ O.x) c.2.2.2.1.1 * O.b c.2.2.2.2.2 := by
  obtain ⟨hdt, hg, -, hP, hP'⟩ := mem_confs.mp hc
  have hpos : 0 < aProd c.2.1 * prodTup c.1 := Nat.mul_pos (aProd_pos hg) (prodTup_pos hdt)
  have hdiv : (O.sA l c).1.1 / prodTup (O.sA l c).2 = c.2.2.2.1.1 := by
    unfold sA vA
    simp only
    rw [prodTup_ins]
    exact Nat.mul_div_cancel_left _ hpos
  unfold fv
  rw [hdiv, if_pos ⟨(mem_caixa.mp hP).1, (mem_caixa.mp hP').2⟩]
  rfl

/-- `f(sB) = ν(r)·b(n)`. -/
theorem fv_sB (l : O.J → Fin (O.nA + 1)) {c : O.Conf} (hc : c ∈ O.confs) :
    O.fv (O.sB l c) = nuZ (zz O.ζ O.x) c.2.2.2.2.1 * O.b c.2.2.2.1.2 := by
  obtain ⟨hdt, -, hf, hP, hP'⟩ := mem_confs.mp hc
  have hpos : 0 < aProd c.2.2.1 * prodTup c.1 := Nat.mul_pos (aProd_pos hf) (prodTup_pos hdt)
  have hdiv : (O.sB l c).1.1 / prodTup (O.sB l c).2 = c.2.2.2.2.1 := by
    unfold sB vB
    simp only
    rw [prodTup_ins]
    exact Nat.mul_div_cancel_left _ hpos
  unfold fv
  rw [hdiv, if_pos ⟨(mem_caixa.mp hP').1, (mem_caixa.mp hP).2⟩]
  rfl

/-- O determinante dividido por `d` é o `t` de (9.6). -/
theorem det_div_sA_sB (l : O.J → Fin (O.nA + 1)) {c : O.Conf} (hc : c ∈ O.confs) :
    detN (O.sA l c).1 (O.sB l c).1 / (prodTup (dPos (O.sA l c).2 l) : ℤ)
      = O.tdet c.2.2.1 c.2.1 c.2.2.2.1 c.2.2.2.2 := by
  obtain ⟨hdt, -, -, -, -⟩ := mem_confs.mp hc
  have hd : (prodTup c.1 : ℤ) ≠ 0 := by exact_mod_cast (prodTup_pos hdt).ne'
  unfold sA sB vA vB
  simp only
  rw [dPos_ins, detN_conf, Int.mul_ediv_cancel_left _ hd]
  unfold Dados.tdet
  rfl

/-- **O termo de uma configuração é o termo do par de estados.** -/
theorem termoC_eq (Dd : ℝ) (l : O.J → Fin (O.nA + 1)) {c : O.Conf} (hc : c ∈ O.confs)
    (hC : O.condC Dd c) :
    O.termoC Dd c = (O.fv (O.sA l c) : ℂ) * O.termoT Dd l (O.sA l c) (O.sB l c) *
      (O.fv (O.sB l c) : ℂ) := by
  have hcomp : compat l (O.sA l c).2 (O.sB l c).2 := by
    unfold sA sB
    rw [compat_ins]
    intro i
    exact ⟨(hC.1 i).2.2, (hC.1 i).2.1⟩
  have hdP : dPos (O.sA l c).2 l = c.1 := by unfold sA; exact dPos_ins l _ _
  have hbA : bPos (O.sA l c).2 l = c.2.1 := by unfold sA; exact bPos_ins l _ _
  have hbB : bPos (O.sB l c).2 l = c.2.2.1 := by unfold sB; exact bPos_ins l _ _
  have hT : O.termoT Dd l (O.sA l c) (O.sB l c) =
      (O.pesoT Dd l (O.sA l c) (O.sB l c) : ℂ) *
        Hmin O.L O.A₀ O.Y (O.tdet c.2.2.1 c.2.1 c.2.2.2.1 c.2.2.2.2) (aProd c.2.2.1)
          (aProd c.2.1) := by
    unfold termoT
    rw [if_pos ⟨hcomp, by rw [hdP]; exact hC.2.1, by rw [hdP]; exact hC.2.2.1⟩,
      det_div_sA_sB l hc, hbA, hbB]
  rw [hT, fv_sA l hc, fv_sB l hc]
  unfold termoC pesoT
  rw [if_pos hC, hdP, hbA, hbB]
  unfold Dados.pp Dados.hmin Dados.peso
  push_cast
  ring

/-- **A ponte numa posição `l`**: Σ_{s,s'} f(s)·termoT_l(s,s')·f(s') = Σ_c termoC c. -/
theorem ponte_l (Dd : ℝ) (l : O.J → Fin (O.nA + 1)) :
    ∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd,
        (O.fv s : ℂ) * O.termoT Dd l s s' * (O.fv s' : ℂ)
      = ∑ c ∈ O.confs, O.termoC Dd c := by
  rw [← Finset.sum_product' (f := fun s s' => (O.fv s : ℂ) * O.termoT Dd l s s' * (O.fv s' : ℂ))]
  symm
  refine Finset.sum_bij_ne_zero (fun c _ _ => (O.sA l c, O.sB l c)) ?_ ?_ ?_ ?_
  · -- a imagem está nos estados
    intro c hc hne
    have hC : O.condC Dd c := by
      by_contra h; apply hne; unfold termoC; rw [if_neg h]
    obtain ⟨hdt, hg, hf, -, -⟩ := mem_confs.mp hc
    rw [Finset.mem_product, mem_estados, mem_estados]
    refine ⟨⟨hC.2.2.2.1, ?_, ?_⟩, ⟨hC.2.2.2.2, ?_, ?_⟩⟩
    · unfold sA
      exact (ins_mem_Tup l _ _).mpr ⟨hdt, hg, fun i j => (hC.1 i).1 j⟩
    · unfold sA vA; simp only; rw [prodTup_ins]; exact Dvd.intro _ rfl
    · unfold sB
      exact (ins_mem_Tup l _ _).mpr ⟨hdt, hf, fun i j => (hC.1 i).2.1 j⟩
    · unfold sB vB; simp only; rw [prodTup_ins]; exact Dvd.intro _ rfl
  · -- injetividade
    intro c₁ hc₁ _ c₂ hc₂ _ h
    obtain ⟨hdt₁, hg₁, hf₁, -, -⟩ := mem_confs.mp hc₁
    have hA : O.sA l c₁ = O.sA l c₂ := congrArg Prod.fst h
    have hB : O.sB l c₁ = O.sB l c₂ := congrArg Prod.snd h
    have hx : aProd c₁.2.1 * prodTup c₁.1 * c₁.2.2.2.1.1
        = aProd c₂.2.1 * prodTup c₂.1 * c₂.2.2.2.1.1 := congrArg (fun s : O.Est => s.1.1) hA
    have hy : c₁.2.2.2.2.2 = c₂.2.2.2.2.2 := congrArg (fun s : O.Est => s.1.2) hA
    have ht : ins l c₁.2.1 c₁.1 = ins l c₂.2.1 c₂.1 := congrArg (fun s : O.Est => s.2) hA
    have hx' : aProd c₁.2.2.1 * prodTup c₁.1 * c₁.2.2.2.2.1
        = aProd c₂.2.2.1 * prodTup c₂.1 * c₂.2.2.2.2.1 := congrArg (fun s : O.Est => s.1.1) hB
    have hy' : c₁.2.2.2.1.2 = c₂.2.2.2.1.2 := congrArg (fun s : O.Est => s.1.2) hB
    have ht' : ins l c₁.2.2.1 c₁.1 = ins l c₂.2.2.1 c₂.1 := congrArg (fun s : O.Est => s.2) hB
    obtain ⟨hg, hdt⟩ := ins_inj ht
    obtain ⟨hf, -⟩ := ins_inj ht'
    rw [hg, hdt] at hx
    rw [hf, hdt] at hx'
    have hpos₂ : 0 < aProd c₂.2.1 * prodTup c₂.1 := by
      rw [← hg, ← hdt]; exact Nat.mul_pos (aProd_pos hg₁) (prodTup_pos hdt₁)
    have hpos₂' : 0 < aProd c₂.2.2.1 * prodTup c₂.1 := by
      rw [← hf, ← hdt]; exact Nat.mul_pos (aProd_pos hf₁) (prodTup_pos hdt₁)
    have hm := Nat.eq_of_mul_eq_mul_left hpos₂ hx
    have hr := Nat.eq_of_mul_eq_mul_left hpos₂' hx'
    exact Prod.ext hdt (Prod.ext hg (Prod.ext hf (Prod.ext (Prod.ext hm hy') (Prod.ext hr hy))))
  · -- sobrejetividade
    intro ss hss hne
    rw [Finset.mem_product] at hss
    obtain ⟨hs, hs'⟩ := hss
    obtain ⟨s, s'⟩ := ss
    simp only at hs hs' hne
    have hfs : O.fv s ≠ 0 := by
      intro h; apply hne; rw [h]; simp
    have hfs' : O.fv s' ≠ 0 := by
      intro h; apply hne; rw [h]; simp
    have hTn : O.termoT Dd l s s' ≠ 0 := by
      intro h; apply hne; rw [h]; simp
    have hcondT : compat l s.2 s'.2 ∧ Dd ≤ (prodTup (dPos s.2 l) : ℝ) ∧
        (prodTup (dPos s.2 l) : ℝ) < 2 * Dd := by
      by_contra h; apply hTn; unfold termoT; rw [if_neg h]
    have hfs1 : s.1.1 / prodTup s.2 ∈ Finset.Ioc O.u₁ O.v₁ ∧ s.1.2 ∈ Finset.Ioc O.u₂ O.v₂ := by
      by_contra h; apply hfs; unfold fv; rw [if_neg h]
    have hfs1' : s'.1.1 / prodTup s'.2 ∈ Finset.Ioc O.u₁ O.v₁ ∧
        s'.1.2 ∈ Finset.Ioc O.u₂ O.v₂ := by
      by_contra h; apply hfs'; unfold fv; rw [if_neg h]
    obtain ⟨hcs, hts, hdvs⟩ := mem_estados.mp hs
    obtain ⟨hcs', hts', hdvs'⟩ := mem_estados.mp hs'
    have hdd : dPos s'.2 l = dPos s.2 l := hcondT.1.1
    set c : O.Conf := (dPos s.2 l, bPos s.2 l, bPos s'.2 l,
      (s.1.1 / prodTup s.2, s'.1.2), (s'.1.1 / prodTup s'.2, s.1.2)) with hcdef
    have hc : c ∈ O.confs := by
      rw [mem_confs]
      refine ⟨dPos_mem_Tup hts l, bPos_mem_Afam hts l, bPos_mem_Afam hts' l, ?_, ?_⟩
      · rw [mem_caixa]; exact ⟨hfs1.1, hfs1'.2⟩
      · rw [mem_caixa]; exact ⟨hfs1'.1, hfs1.2⟩
    have hvA : O.vA c = s.1 := by
      unfold vA
      rw [hcdef]
      simp only
      rw [← prodTup_split, Nat.mul_div_cancel' hdvs]
    have hvB : O.vB c = s'.1 := by
      unfold vB
      rw [hcdef]
      simp only
      rw [← hdd, ← prodTup_split, Nat.mul_div_cancel' hdvs']
    have htA : ins l c.2.1 c.1 = s.2 := by rw [hcdef]; exact ins_bPos_dPos s.2 l
    have htB : ins l c.2.2.1 c.1 = s'.2 := by
      rw [hcdef]; simp only; rw [← hdd]; exact ins_bPos_dPos s'.2 l
    have himg : (O.sA l c, O.sB l c) = (s, s') := by
      unfold sA sB
      rw [hvA, hvB, htA, htB]
    have hC : O.condC Dd c := by
      refine ⟨fun i => ⟨fun j => ?_, fun j => ?_, ?_⟩, hcondT.2.1, hcondT.2.2, ?_, ?_⟩
      · exact bPos_fora hts l i j
      · intro h
        have := hcondT.1.2 i ((l i).succAbove j)
        apply this
        rw [hcdef] at h
        exact h.symm
      · exact hcondT.1.2 i (l i)
      · rw [hvA]; exact hcs
      · rw [hvB]; exact hcs'
    refine ⟨c, hc, ?_, himg⟩
    have hsA : O.sA l c = s := (Prod.mk.injEq _ _ _ _ ▸ himg).1
    have hsB : O.sB l c = s' := (Prod.mk.injEq _ _ _ _ ▸ himg).2
    rw [termoC_eq Dd l hc hC, hsA, hsB]
    exact hne
  · -- os valores coincidem
    intro c hc hne
    have hC : O.condC Dd c := by
      by_contra h; apply hne; unfold termoC; rw [if_neg h]
    exact termoC_eq Dd l hc hC

/-- **A ponte (9.12), primeira metade**: `Pair Dd = Σ_{c ∈ confs} termoC Dd c`. -/
theorem Pair_eq (Dd : ℝ) : O.Pair Dd = ∑ c ∈ O.confs, O.termoC Dd c := by
  set κ : ℂ := ((1 / ((O.nA + 1 : ℝ) ^ O.J.card) : ℝ) : ℂ) with hκ
  have e1 : ∀ s s', (O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ)
      = ∑ l : O.J → Fin (O.nA + 1), κ * ((O.fv s : ℂ) * O.termoT Dd l s s' * (O.fv s' : ℂ)) := by
    intro s s'
    unfold nucleo
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hκ]; ring
  unfold Pair
  simp_rw [e1]
  rw [Finset.sum_congr rfl (fun s _ => Finset.sum_comm), Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp_rw [ponte_l]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    nsmul_eq_mul, ← mul_assoc]
  have h1 : κ * ((((O.nA + 1) ^ O.J.card : ℕ) : ℂ)) = 1 := by
    rw [hκ]
    have hpos : (0 : ℝ) < ((O.nA : ℝ) + 1) ^ O.J.card := by positivity
    push_cast
    field_simp
  rw [h1, one_mul]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.termoC_eq
#print axioms H1Lichtman.DadosOp.ponte_l
#print axioms H1Lichtman.DadosOp.Pair_eq
