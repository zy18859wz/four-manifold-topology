import TowerSpectrum
import TauCeti.GroupTheory.GraphOfGroups.BassSerreTree
import SegmentStabilizers

/-! Torsion in graphs of groups and its exclusion from the concrete surgery histories
of Niu v2, Lemma 6.3. -/
namespace EmbeddedSurfaces.TowerTorsion
open TauCeti TauCeti.GraphOfGroups Amalgam Alexander RecognizedTower
open scoped Pointwise

/-- A finite-order element has a fixed vertex in an action on a tree without inversions. -/
theorem finiteOrder_fixes {G : Type*} [Group G] (T : GTree G) {x : G} (hx : IsOfFinOrder x) :
    ∃ v : T.V, x • v = v := by
  obtain ⟨n,hn,hpow⟩ := hx.exists_pow_eq_one
  have h : T.IsElliptic (x ^ n) := hpow ▸ T.isElliptic_one
  exact (GTree.isElliptic_pow_iff.mp h).resolve_right hn.ne'

private theorem trivial_image {G K : Type*} [Group G] [Group K] [IsMulTorsionFree G]
    (f : G →* K) (hi : Function.Injective f) (x : G) (hx : IsOfFinOrder (f x)) : f x = 1 := by
  obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
  have he : x ^ n = 1 := hi (by simpa only [map_pow,map_one] using h)
  exact (congrArg f ((isOfFinOrder_iff_eq_one x).mp (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,he⟩))).trans f.map_one

/-- The full graph-of-groups assertion of Lemma 6.3, with the fundamental group in
its based graph-of-groups path model and arbitrary graph and base vertex. -/
theorem graphOfGroups {Γ : SerreGraph} (A : GraphOfGroups Γ) (a : Γ.V)
    (h : ∀ v, IsMulTorsionFree (A.vertexGroup v)) : IsMulTorsionFree (π₁ A a) := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hne hx
  obtain ⟨v,hv⟩ := finiteOrder_fixes (bassSerreTree A a) hx
  obtain ⟨b,p,rfl⟩ := bassSerreVertex_surjective v
  have hm : x ∈ MulAction.stabilizer (π₁ A a) (bassSerreVertex p) := hv
  rw [stabilizer_bassSerreVertex] at hm
  obtain ⟨u,rfl⟩ := hm
  let := h b
  exact hne (trivial_image _ (π₁.vertexHom_injective p) u hx)

/-- A finite-order element of the actual binary pushout lies in a conjugate of a
vertex subgroup. There is no torsion assumption in this localization statement. -/
theorem amalgam_torsion_in_vertex {A B : Type u} {C : Type v} [Group A] [Group B] [Group C]
    (l : C →* A) (j : C →* B) (hl : Function.Injective l) (hj : Function.Injective j)
    (x : GroupPushout l j) (hx : IsOfFinOrder x) :
    ∃ q : GroupPushout l j, (∃ a : A, x = MulAut.conj q (left l j a)) ∨
      (∃ b : B, x = MulAut.conj q (right l j b)) := by
  let T := Segment.tree l j hl hj
  obtain ⟨v,hv⟩ := finiteOrder_fixes T hx
  have hm : x ∈ MulAction.stabilizer (GroupPushout l j) v := hv
  obtain ⟨q,hq|hq⟩ := Segment.vertex_stabilizer l j hl hj v
  · obtain ⟨_,⟨a,rfl⟩,e⟩ := hq ▸ hm
    exact ⟨q,Or.inl ⟨a,e.symm⟩⟩
  · obtain ⟨_,⟨b,rfl⟩,e⟩ := hq ▸ hm
    exact ⟨q,Or.inr ⟨b,e.symm⟩⟩

/-- Torsion-free vertex groups give a torsion-free binary amalgam. -/
theorem amalgam {A B : Type u} {C : Type v} [Group A] [Group B] [Group C]
    [IsMulTorsionFree A] [IsMulTorsionFree B] (l : C →* A) (j : C →* B)
    (hl : Function.Injective l) (hj : Function.Injective j) : IsMulTorsionFree (GroupPushout l j) := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hne hx
  have hs : ∀ i, Function.Injective (edge l j i) := by rintro (_|_); exact hl; exact hj
  obtain ⟨q,⟨a,rfl⟩ | ⟨b,rfl⟩⟩ := amalgam_torsion_in_vertex l j hl hj x hx
  · exact hne (trivial_image ((MulAut.conj q).toMonoidHom.comp (left l j))
      ((MulAut.conj q).injective.comp (Monoid.PushoutI.of_injective hs false)) a hx)
  · exact hne (trivial_image ((MulAut.conj q).toMonoidHom.comp (right l j))
      ((MulAut.conj q).injective.comp (Monoid.PushoutI.of_injective hs true)) b hx)

theorem disk {G K : Type u} [Group G] [Group K] [IsMulTorsionFree G] [IsMulTorsionFree K]
    (a : Marking G) (b : Marking K) : IsMulTorsionFree (Disk.Pushout a b) :=
  amalgam (powers a) (powers b) (Function.LeftInverse.injective (character_powers a))
    (Function.LeftInverse.injective (character_powers b))

theorem rim {G K : Type u} [Group G] [Group K] [IsMulTorsionFree G] [IsMulTorsionFree K]
    (a : Marking G) (b : Marking K) (h : G) (hc : Commute a.meridian h)
    (hi : Function.Injective (Rim.oldEdge a h hc)) : IsMulTorsionFree (Rim.Pushout a b h hc) :=
  amalgam _ _ hi (Rim.proj_split b).injective

/-- The preparation's index tracks only its vertical labels; this recursion records the
disk knot factors as well. -/
def factors {base old : MarkedGroup.{u}} {ks : List MarkedGroup.{u}}
    (P : PreliminarySpectrum.Preparation base old ks) : List MarkedGroup.{u} :=
  match P with
  | .start => []
  | .disk S k _ => k :: factors S
  | .rim S k _ _ _ => k :: factors S

theorem preparation {base old : MarkedGroup.{u}} {ks : List MarkedGroup.{u}}
    (P : PreliminarySpectrum.Preparation base old ks) (origin : IsMulTorsionFree base.carrier)
    (knots : ∀ k ∈ factors P, IsMulTorsionFree k.carrier) : IsMulTorsionFree old.carrier := by
  induction P with
  | start => exact origin
  | disk S k _ ih =>
    let := ih (fun j hj => knots j (List.mem_cons_of_mem _ hj))
    let := knots k (List.mem_cons_self ..)
    exact disk _ _
  | rim S k h hc H ih =>
    let := ih (fun j hj => knots j (List.mem_cons_of_mem _ hj))
    let := knots k (List.mem_cons_self ..)
    exact rim _ _ h hc H.edgeInjective

theorem rimHistory {I : Type w} {S A : MarkedGroup.{u}} {ks : I → MarkedGroup.{u}} {idx : List I}
    (P : TowerSpectrum.RimHistory S ks A idx) (seed : IsMulTorsionFree S.carrier)
    (knots : ∀ i ∈ idx, IsMulTorsionFree (ks i).carrier) : IsMulTorsionFree A.carrier := by
  induction P with
  | start => exact seed
  | add prev i fresh h hc H ih =>
    let := ih (fun j hj => knots j (by simp [hj]))
    let := knots i (by simp)
    exact rim _ _ h hc H.edgeInjective

/-- Lemma 6.3 for a complete chronological history of preliminary disk/vertical
surgeries followed by recognized rim surgeries. Only the original group and the
actual knot factors used on the history are required to be torsion-free. -/
theorem history {P : Type v} [Group P] {I : Type w} {base : MarkedGroup.{u}}
    {S A : State.{u} P} {V : List MarkedGroup.{u}} {L : I → MarkedGroup.{u}} {rs : List (I × P)}
    (prep : PreliminarySpectrum.Preparation base S.toMarkedGroup V)
    (h : History S L A rs) (origin : IsMulTorsionFree base.carrier)
    (oldKnots : ∀ k ∈ factors prep, IsMulTorsionFree k.carrier)
    (knots : ∀ i ∈ rs.map Prod.fst, IsMulTorsionFree (L i).carrier) : IsMulTorsionFree A.carrier :=
  rimHistory (TowerSpectrum.underlyingHistory h) (preparation prep origin oldKnots) knots

/-- A faithful meridional character embeds the origin into the infinite cyclic
group, so the torsion-free origin condition is automatic for the initial cyclic group. -/
theorem origin_of_faithful {A : Type*} [Group A] (a : Marking A) (hi : Function.Injective a.character) :
    IsMulTorsionFree A := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hne hx
  apply hne
  apply hi
  rw [map_one]
  obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
  exact (isOfFinOrder_iff_eq_one _).mp (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,by simpa only [map_pow,map_one] using congrArg a.character h⟩)

/-- The exact no-involutions input to the axis criterion follows at every torsion-free stage. -/
theorem no_involutions {G : Type*} [Group G] (h : IsMulTorsionFree G) (x : G) (hx : x^2=1) : x=1 :=
  (isOfFinOrder_iff_eq_one x).mp (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,hx⟩)

/-- The full clean-axis criterion at the end of a surgery history, without a
separate torsion or no-involutions assumption on that exterior group. -/
theorem axis_on_history {P : Type v} [Group P] {I : Type w} {base : MarkedGroup.{u}}
    {S A : State.{u} P} {V : List MarkedGroup.{u}} {L : I → MarkedGroup.{u}} {rs : List (I × P)}
    (prep : PreliminarySpectrum.Preparation base S.toMarkedGroup V)
    (h : History S L A rs) (origin : IsMulTorsionFree base.carrier)
    (oldKnots : ∀ k ∈ factors prep, IsMulTorsionFree k.carrier)
    (knots : ∀ i ∈ rs.map Prod.fst, IsMulTorsionFree (L i).carrier)
    (T : GTree A.carrier) (d : A.carrier) (hd : T.IsHyperbolic d)
    (fixed : fixingSubgroup A.carrier (T.axis d) = Subgroup.zpowers A.mark.meridian)
    (alt : (∀ g ∈ MulAction.stabilizer A.carrier (T.axis d), ∃ n : ℤ,
      ∀ v ∈ T.axis d, g • v = d ^ n • v) ∨ (A.mark.character d = 1 ∧ FreeBoundary.RootFree d)) :
    ∃ hc : Commute A.mark.meridian d, Function.Injective (AxisRigidity.lattice hc) ∧
      MulAction.stabilizer A.carrier (T.axis d) = (AxisRigidity.lattice hc).range ∧
        ∀ m n : ℤ, n ≠ 0 →
          {g : A.carrier | g⁻¹ * (A.mark.meridian ^ m * d ^ n) * g ∈ (AxisRigidity.lattice hc).range} =
            ((AxisRigidity.lattice hc).range : Set A.carrier) ∧
          Subgroup.centralizer {A.mark.meridian ^ m * d ^ n} = (AxisRigidity.lattice hc).range :=
  AxisRigidity.axis_criterion T hd A.mark.character A.mark.positive fixed
    (no_involutions (history prep h origin oldKnots knots)) alt

#print axioms axis_on_history
#print axioms graphOfGroups
#print axioms amalgam_torsion_in_vertex
#print axioms amalgam
#print axioms disk
#print axioms rim
#print axioms preparation
#print axioms rimHistory
#print axioms history
#print axioms origin_of_faithful
#print axioms no_involutions
end EmbeddedSurfaces.TowerTorsion
