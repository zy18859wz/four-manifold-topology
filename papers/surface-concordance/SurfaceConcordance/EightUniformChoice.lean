import SurfaceConcordance.EightUniformExtension

/-! The disk can be lifted to either sheet. The exchange map is constructed
from the two-point fibers and is smooth by the local inverse theorem. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
open Filter

variable {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E]
    [ChartedSpace (Euc 4) Y] [ChartedSpace (Euc 4) E]
    {q : C(E,Y)} [T2Space E]

theorem swap_sheets (two : ∀ y,Nat.card (q ⁻¹' {y}) = 2)
    (dq : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ q) :
    ∃ σ : Diffeomorph (𝓡 4) (𝓡 4) E E ∞,
      (∀ e,q (σ e) = q e) ∧ (∀ e,σ e ≠ e) ∧ (∀ e,σ (σ e) = e) ∧
      (∀ e x,q x = q e → x = e ∨ x = σ e) := by
  have pair (e : E) : ∃ z : E,q z = q e ∧ z ≠ e ∧ ∀ x,q x = q e → x = e ∨ x = z := by
    obtain ⟨a,b,ne,all⟩ := Nat.card_eq_two_iff.mp (two (q e))
    have cases (x : E) (h : q x = q e) : x = a.val ∨ x = b.val := by
      have ha : (⟨x,h⟩ : ↥(q ⁻¹' {q e})) ∈ ({a,b} : Set _) := by rw [all]; exact mem_univ _
      exact (show (⟨x,h⟩ : ↥(q ⁻¹' {q e})) = a ∨ _ from ha).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    rcases cases e rfl with he | he
    · exact ⟨b.val,b.property,fun be => ne (Subtype.ext (he.symm.trans be.symm)),
        fun x h => (cases x h).imp (fun i => i.trans he.symm) id⟩
    · exact ⟨a.val,a.property,fun ae => ne (Subtype.ext (ae.trans he)),
        fun x h => (cases x h).symm.imp (fun i => i.trans he.symm) id⟩
  choose σ over free all using pair
  have inv (e : E) : σ (σ e) = e := by
    exact ((all (σ e) e (over e).symm).resolve_left (free e).symm).symm
  have sm : ContMDiff (𝓡 4) (𝓡 4) ∞ σ := by
    intro e
    let d := dq (σ e)
    have hs := d.contMDiffAt_localInverse
    have right := d.localInverse_eventuallyEq_right
    rw [over e] at hs right
    have eq : d.localInverse (q e) = σ e := by
      rw [← over e]
      exact d.localInverse_eventuallyEq_left.eq_of_nhds
    obtain ⟨U,V,ou,ov,hu,hv,ds⟩ := t2_separation (free e)
    have reach := (hs.continuousAt.comp q.continuous.continuousAt).preimage_mem_nhds
      (ou.mem_nhds (show d.localInverse (q e) ∈ U by rwa [eq]))
    apply (hs.comp e (dq e).contMDiffAt).congr_of_eventuallyEq
    filter_upwards [reach,ov.mem_nhds hv,q.continuous.continuousAt.eventually right]
      with x hx hy hz
    exact ((all x _ hz).resolve_left (fun eq => disjoint_left.mp ds (Eq.mp (congrArg (· ∈ U) eq) hx) hy)).symm
  exact ⟨⟨⟨σ,σ,inv,inv⟩,sm,sm⟩,over,free,inv,all⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable [ConnectedSpace S] [SecondCountableTopology E] [IsManifold (𝓡 4) ∞ E]
    [IsManifold (𝓡 4) ∞ Y] {R : Set S} {u v : C(S,E)}

/-- For each choice of the sheet at one point there are precise endpoint
lifts, unique for that choice, and a smooth isotopy relative to all of R. -/
theorem IsotopyOn.either_sheet (iso : IsotopyOn R u v) (cov : IsCoveringMap q)
    (two : ∀ y,Nat.card (q ⁻¹' {y}) = 2) (dq : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ q)
    {s : S} (hs : s ∈ R) {e : E} (he : q e = q (u s)) :
    ∃ U V : C(S,E), (q : E → Y) ∘ U = (q : E → Y) ∘ u ∧
      (q : E → Y) ∘ V = (q : E → Y) ∘ v ∧ U s = e ∧ V s = e ∧
      IsotopyOn R U V ∧
      (∀ U' : C(S,E), (q : E → Y) ∘ U' = (q : E → Y) ∘ u → U' s = e → U' = U) ∧
      (∀ V' : C(S,E), (q : E → Y) ∘ V' = (q : E → Y) ∘ v → V' s = e → V' = V) := by
  obtain ⟨σ,over,_,_,pair⟩ := swap_sheets two dq
  obtain ⟨j,proj,point⟩ : ∃ j : Diffeomorph (𝓡 4) (𝓡 4) E E ∞,
      (∀ x,q (j x) = q x) ∧ j (u s) = e := by
    rcases pair _ _ he with h | h
    · exact ⟨Diffeomorph.refl _ _ _,fun _ => rfl,h.symm⟩
    · exact ⟨σ,over,h.symm⟩
  obtain ⟨A,start,finish,fix,sm,emb⟩ := iso
  let J : C(E,E) := ⟨j,j.continuous⟩
  have pt : J (v s) = e :=
    (congrArg J ((finish s).symm.trans (fix s hs 1))).trans point
  have unique (a : C(S,E)) (at_s : J (a s) = e) (b : C(S,E))
      (pr : (q : E → Y) ∘ b = (q : E → Y) ∘ a) (mark : b s = e) : b = J.comp a :=
    ContinuousMap.ext (congrFun (cov.eq_of_comp_eq b.continuous (J.comp a).continuous
      (pr.trans (funext fun x => (proj (a x)).symm)) s (mark.trans at_s.symm)))
  refine ⟨J.comp u,J.comp v,funext fun x => proj _,funext fun x => proj _,point,pt,
    ?_,unique u point,unique v pt⟩
  exact ⟨J.comp A,fun x => congrArg J (start x),fun x => congrArg J (finish x),
    fun x hx t => congrArg J (fix x hx t),
    trace_smooth q dq A (J.comp A) q (fun z => proj _) (fun _ => dq _) sm emb
      (fun t => j.injective.comp (emb t).isEmbedding.injective)⟩

end SurfaceConcordance.Sum.Glue.Six.History
