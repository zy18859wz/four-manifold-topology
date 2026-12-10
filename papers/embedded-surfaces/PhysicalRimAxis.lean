import SeedPrimitive

/-! A reduced two-syllable word at the two vertices of an actual segment
acts with translation length two. This applies without a preferred common
meridian at the old basepoint. -/
noncomputable section
namespace EmbeddedSurfaces.PhysicalRimAxis
open Function Amalgam TauCeti TauCeti.GTree TauCeti.SerreGraph
open MulAction
universe u
variable {A B : Type u} [Group A] [Group B] {E : Type*} [Group E]
variable (l : E →* A) (j : E →* B) (hl : Injective l) (hj : Injective j)

include hl hj in
private theorem sides (b : Bool) : Injective (edge l j b) := by cases b <;> assumption

theorem alternating (x : B) (y : A) (hx : x∉j.range) (hy : y∉l.range) :
    let T := Segment.tree l j hl hj
    let g := right l j x * left l j y
    T.translationLength g=2 ∧ T.IsHyperbolic g ∧ FreeBoundary.RootFree g := by
  let T := Segment.tree l j hl hj
  let e := Segment.baseDart l j hl hj
  let p := ((T.dart e).toPath).reverse
  let X := right l j x
  let Y := left l j y
  have xf : X • T.tgt e=T.tgt e := by
    apply mem_stabilizer_iff.mp
    rw [Segment.target_stabilizer]; exact ⟨x,rfl⟩
  have yf : Y • T.src e=T.src e := by
    apply mem_stabilizer_iff.mp
    rw [Segment.source_stabilizer]; exact ⟨y,rfl⟩
  have xm : X • e≠e := by
    intro he
    have q := mem_stabilizer_iff.mpr he
    rw [Segment.baseDart_stabilizer] at q
    obtain ⟨z,hz⟩ := q
    apply hx; refine ⟨z,?_⟩
    apply Monoid.PushoutI.of_injective (φ:=edge l j) (sides l j hl hj) true
    exact (edge_identification l j z).symm.trans hz
  have ym : Y • e≠e := by
    intro he
    have q := mem_stabilizer_iff.mpr he
    rw [Segment.baseDart_stabilizer] at q
    obtain ⟨z,hz⟩ := q
    exact hy ⟨z,Monoid.PushoutI.of_injective (φ:=edge l j) (sides l j hl hj) false hz⟩
  have ne : T.tgt e ≠ T.src e := fun h => Segment.endpoint_orbits_disjoint l j hl hj 1 (by simpa using h.symm)
  have res := SeedAxisPath.turned_path T p (by rw [Path.isReduced_reverse]; exact Path.isReduced_toPath ..) ne xf yf
    (fun i hi => by simp [p] at hi; subst i; rw [← T.rev_smul,T.rev_injective.ne_iff]; exact xm)
    (fun i hi => by simp [p] at hi; subst i; rw [← T.rev_smul,T.rev_injective.ne_iff]; exact ym)
  have len : T.translationLength (X*Y)=2 := res.1.trans (by simp [p])
  exact ⟨len,res.2.1,VerticalSeed.length_two_root l j hl hj _ len⟩

private theorem across_two_darts {G : Type*} [Group G] (T : GTree G) (e : T.E) (l x y : G)
    (lf : l • T.tgt e = T.tgt e) (lm : l • e ≠ e)
    (xf : x • T.src e = T.src e) (xm : x • e ≠ e)
    (yf : y • T.src e = T.src e) (ym : y • e ≠ e) :
    let H := x * (l * y * l⁻¹)
    T.translationLength H = 4 ∧ T.IsHyperbolic H ∧
    (T.src e ∈ T.axis H ∧ T.tgt e ∈ T.axis H) ∧
    (T.src (x • e) ∈ T.axis H ∧ T.tgt (x • e) ∈ T.axis H) := by
  let d := (T.dart e).toPath
  let p : T.Path (T.src e) (l • T.src e) := d.comp ((smulPath l d.reverse).cast lf rfl)
  have darts : Path.darts T.toSerreGraph p = [e,T.rev (l • e)] := by
    rw [Path.darts_comp,Path.darts_cast,darts_smulPath,Path.darts_reverse]
    simp [d,T.rev_smul]
  have hp : Path.IsReduced T.toSerreGraph p := by
    apply (Path.isReduced_comp_iff ..).mpr
    refine ⟨Path.isReduced_toPath ..,by rw [Path.isReduced_cast,isReduced_smulPath,Path.isReduced_reverse]; exact Path.isReduced_toPath ..,?_⟩
    intro i hi j hj
    simp [d] at hi
    simp [d] at hj
    subst i; subst j
    simpa only [← T.rev_smul] using T.rev_injective.ne lm
  have len : p.length = 2 := by rw [← Path.length_darts _ p,darts]; rfl
  have ne : T.src e ≠ l • T.src e := by
    intro he
    have h := (T.isAcyclic.dist_eq_length hp).trans len
    rw [← he,dist_self] at h
    contradiction
  have fy : (l*y*l⁻¹) • (l • T.src e) = l • T.src e := by rw [mul_smul,inv_smul_smul,mul_smul,yf]
  have result := SeedAxisPath.turned_path T p hp ne xf fy (fun i hi => by
    simp [darts] at hi; subst i; exact xm) (fun i hi => by
      simp [darts] at hi
      subst i
      rw [mul_smul,inv_smul_smul,mul_smul,Ne,smul_left_cancel_iff,← T.rev_smul,T.rev_injective.eq_iff]
      exact ym)
  exact ⟨result.1.trans (by rw [len]),result.2.1,result.2.2 _ (by simp [darts])⟩

/-- Four-dart translation interval for a product of two signed page letters
on opposite sides of an old vertex translated by the new longitude. -/
theorem four (t : B) (x y : A) (ht : t ∉ j.range) (hx : x ∉ l.range) (hy : y ∉ l.range) :
    let T := Segment.tree l j hl hj
    let g := left l j x * right l j t * left l j y * (right l j t)⁻¹
    T.translationLength g=4 ∧ T.IsHyperbolic g := by
  let T := Segment.tree l j hl hj
  let e := Segment.baseDart l j hl hj
  have tf : right l j t • T.tgt e=T.tgt e := by
    apply mem_stabilizer_iff.mp
    rw [Segment.target_stabilizer]; exact ⟨t,rfl⟩
  have xf (a : A) : left l j a • T.src e=T.src e := by
    apply mem_stabilizer_iff.mp
    rw [Segment.source_stabilizer]; exact ⟨a,rfl⟩
  have tm : right l j t • e≠e := by
    intro eqn
    obtain ⟨z,hz⟩ := Segment.baseDart_stabilizer l j hl hj ▸ mem_stabilizer_iff.mpr eqn
    apply ht; refine ⟨z,?_⟩
    apply Monoid.PushoutI.of_injective (φ:=edge l j) (sides l j hl hj) true
    exact (edge_identification l j z).symm.trans hz
  have xm (a : A) (ha : a∉l.range) : left l j a • e≠e := by
    intro eqn
    obtain ⟨z,hz⟩ := Segment.baseDart_stabilizer l j hl hj ▸ mem_stabilizer_iff.mpr eqn
    exact ha ⟨z,Monoid.PushoutI.of_injective (φ:=edge l j) (sides l j hl hj) false hz⟩
  have res := across_two_darts T e (right l j t) (left l j x) (left l j y) tf tm (xf _) (xm _ hx) (xf _) (xm _ hy)
  simpa only [mul_assoc] using And.intro res.1 res.2.1

theorem interval (t : B) (x y : A) (ht : t ∉ j.range) (hx : x ∉ l.range) (hy : y ∉ l.range) :
    let T := Segment.tree l j hl hj
    let g := left l j x * right l j t * left l j y * (right l j t)⁻¹
    let e := Segment.baseDart l j hl hj
    (T.src e∈T.axis g ∧ T.tgt e∈T.axis g) ∧
    (T.src (left l j x • e)∈T.axis g ∧ T.tgt (left l j x • e)∈T.axis g) := by
  let T := Segment.tree l j hl hj
  let e := Segment.baseDart l j hl hj
  have tf : right l j t • T.tgt e=T.tgt e := by
    apply mem_stabilizer_iff.mp
    rw [Segment.target_stabilizer]; exact ⟨t,rfl⟩
  have xf (a : A) : left l j a • T.src e=T.src e := by
    apply mem_stabilizer_iff.mp
    rw [Segment.source_stabilizer]; exact ⟨a,rfl⟩
  have tm : right l j t • e≠e := by
    intro eqn
    obtain ⟨z,hz⟩ := Segment.baseDart_stabilizer l j hl hj ▸ mem_stabilizer_iff.mpr eqn
    apply ht; refine ⟨z,?_⟩
    apply Monoid.PushoutI.of_injective (φ:=edge l j) (sides l j hl hj) true
    exact (edge_identification l j z).symm.trans hz
  have xm (a : A) (ha : a∉l.range) : left l j a • e≠e := by
    intro eqn
    obtain ⟨z,hz⟩ := Segment.baseDart_stabilizer l j hl hj ▸ mem_stabilizer_iff.mpr eqn
    exact ha ⟨z,Monoid.PushoutI.of_injective (φ:=edge l j) (sides l j hl hj) false hz⟩
  have res := across_two_darts T e (right l j t) (left l j x) (left l j y) tf tm (xf _) (xm _ hx) (xf _) (xm _ hy)
  simpa only [mul_assoc] using res.2.2

end EmbeddedSurfaces.PhysicalRimAxis
#print axioms EmbeddedSurfaces.PhysicalRimAxis.alternating

#print axioms EmbeddedSurfaces.PhysicalRimAxis.four
#print axioms EmbeddedSurfaces.PhysicalRimAxis.interval
