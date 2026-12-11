import SurfaceConcordance.EquivariantSquare

/-! Explicit lift of the mapping-space loop to universal covers. The
specified square over the marked vertex lifts along with the loop. -/
noncomputable section
namespace SurfaceConcordance.Equivariant
open Topology Sum Cell Geometric
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {v : S}
    {f : C(S,X)} (γ : Path f f) {T : SubgroupCover v ⊥} {C : SubgroupCover (f v) ⊥}
    (t : Deck T) (d : Deck C) [LocallyPathConnectedSpace S] [LocallyCompactSpace S]

theorem lift_and_square (a : Fill (trace γ v)) :
    ∃ F : C(T.Total,C.Total), ∃ L : F.Homotopy F, ∃ K : C(I × I,C.Total),
      F T.point = C.point ∧ (∀ z, C.projection (F z) = f (T.projection z)) ∧
      (∀ g z, F (t.move g z) = d.move (FundamentalGroup.map f v g) (F z)) ∧
      (∀ s z, C.projection (L (s,z)) = γ s (T.projection z)) ∧
      (∀ g s z, L (s,t.move g z) = d.move (FundamentalGroup.map f v g) (L (s,z))) ∧
      (∀ z, C.projection (K z) = square a z) ∧ (∀ s, K (0,s) = L (s,T.point)) ∧
      (∀ s, K (1,s) = C.point) ∧ (∀ r, K (r,0) = C.point) ∧ (∀ r, K (r,1) = C.point) := by
  obtain ⟨F,⟨base,proj⟩,_⟩ := based_map f T C
  have pr (z : T.Total) : C.projection (F z) = f (T.projection z) := congrFun proj z
  have comm := map_commutes f t d F base pr
  let H : C(I × T.Total,X) := ⟨fun z => γ z.1 (T.projection z.2),
    (loopHomotopy γ).continuous.comp (continuous_fst.prodMk
      (T.projection.continuous.comp continuous_snd))⟩
  have ini (z : T.Total) : H (0,z) = C.projection (F z) :=
    ((loopHomotopy γ).apply_zero _).trans (pr z).symm
  let L := C.covering.liftHomotopy H F ini
  have over (s : I) (z : T.Total) : C.projection (L (s,z)) = γ s (T.projection z) :=
    congrFun (C.covering.liftHomotopy_lifts H F ini) (s,z)
  have first (z : T.Total) : L (0,z) = F z := C.covering.liftHomotopy_zero H F ini z
  let l : C(I,C.Total) := ⟨fun s => L (s,T.point), L.continuous.comp
    (continuous_id.prodMk continuous_const)⟩
  obtain ⟨K,kp,kl,kr,kb,kt,last⟩ := lift_square C a l
    (fun s => (over _ _).trans (congrArg (γ s) T.over)) ((first _).trans base)
  have final (z : T.Total) : L (1,z) = F z := by
    apply congrFun (C.covering.eq_of_comp_eq (L.continuous.comp
      (continuous_const.prodMk continuous_id)) F.continuous _ T.point (last.trans base.symm)) z
    funext y
    exact (over 1 y).trans (((loopHomotopy γ).apply_one _).trans (pr y).symm)
  refine ⟨F,⟨L,first,final⟩,K,base,pr,comm,over,?_,kp,kl,kr,kb,kt⟩
  intro g s z
  let h := FundamentalGroup.map f v g
  have ini' : L (0,t.move g z) = d.move h (L (0,z)) := by
    rw [first,first]; exact comm g z
  apply congrFun (C.covering.eq_of_comp_eq
    (L.continuous.comp (continuous_id.prodMk continuous_const))
    ((d.move h).continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
    _ (0:I) ini') s
  funext u
  change C.projection (L (u,t.move g z)) = C.projection (d.move h (L (u,z)))
  rw [over,t.over,d.over,over]

theorem lift_loop (nul : (trace γ v).Homotopic (Path.refl (f v))) :
    ∃ F : C(T.Total,C.Total), ∃ L : F.Homotopy F, F T.point = C.point ∧
      (∀ z, C.projection (F z) = f (T.projection z)) ∧
      (∀ g z, F (t.move g z) = d.move (FundamentalGroup.map f v g) (F z)) ∧
      (∀ s z, C.projection (L (s,z)) = γ s (T.projection z)) ∧
      ∀ g s z, L (s,t.move g z) = d.move (FundamentalGroup.map f v g) (L (s,z)) := by
  obtain ⟨H⟩ := nul
  obtain ⟨F,L,_,base,pr,comm,over,eqv,_⟩ := lift_and_square γ t d (nullSquare H)
  exact ⟨F,L,base,pr,comm,over,eqv⟩

end SurfaceConcordance.Equivariant
