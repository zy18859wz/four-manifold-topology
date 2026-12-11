import SurfaceConcordance.InsertDiskPinch
import SurfaceConcordance.InsertDiskLocal
import SurfaceConcordance.InsertDiskGlue

/-! Relative disk coaction. If continuous maps agree off a single cell,
their difference is represented by a single sphere, for every representative
of the resulting based cubical homotopy class. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Geometric Topology Set
open scoped Manifold ContDiff
variable {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T] [CompactSpace T] [T2Space T]
    (c : Chart T) (sc : SmoothChart c)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [T2Space S]
    [SecondCountableTopology S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    {X : Type*} [TopologicalSpace X]

theorem Disk.restrict_rel {Y : Type*} [TopologicalSpace Y] {A B : C(Y,X)} {U V : Set Y}
    (h : A.HomotopicRel B V) (sub : U ⊆ V) : A.HomotopicRel B U := by
  obtain ⟨H⟩ := h
  exact ⟨{ H with prop' := fun t z hz => H.eq_fst t (sub hz) }⟩

include sc
variable (A B : C(S × I,X)) (e : C(Box,S × I)) (emb : IsEmbedding e)
    (int : ∀ z, (e z).2 ≠ 0 ∧ (e z).2 ≠ 1)
    (outside : ∀ u, u ∉ e '' (Cube.boundary (Fin 3))ᶜ → B u = A u)
include emb int outside

theorem disk_difference_rel :
    ∃ P : Pinch S c, ∃ β : PiThree X (A P.x), ∀ (b : C(T,X)) (hb : b c.pole = A P.x),
      atPole c b hb = β → B.HomotopicRel (P.glue A b hb) (e '' (Cube.boundary (Fin 3))ᶜ)ᶜ := by
  let O := e '' (Cube.boundary (Fin 3))ᶜ
  have interior (z : Box) : 0 < (e z).2 ∧ (e z).2 < 1 :=
    ⟨lt_of_le_of_ne bot_le (int z).1.symm,lt_of_le_of_ne le_top (int z).2⟩
  have op : IsOpen O := External.cell_interior_open (cyl 2) 3
    (by simp [Module.finrank_prod,Euc]) e emb (fun z => cylInterior _ (interior z))
  obtain ⟨P,_,hm,sub,fix⟩ := pinch_inside c sc (e Disk.mid) (interior Disk.mid) O op
    ⟨Disk.mid,Disk.mid_off,rfl⟩
  obtain ⟨D,rel,eq⟩ := Disk.localize (A.comp P.d) B e emb.injective op
    (fun z hz => by rw [ContinuousMap.comp_apply,fix _ hz,outside _ hz])
    P.j.source P.j.open_source hm
  obtain ⟨a,ha,rfl⟩ := P.glue_factor A D eq
  refine ⟨P,atPole c a ha,fun b hb h => rel.trans ?_⟩
  exact Disk.restrict_rel (P.glue_rel A a b ha hb h.symm) (compl_subset_compl.mpr sub)

theorem disk_difference :
    ∃ P : Pinch S c, ∃ β : PiThree X (A P.x), ∀ (b : C(T,X)) (hb : b c.pole = A P.x),
      atPole c b hb = β → B.HomotopicRel (P.glue A b hb) {u | u.2 = 0 ∨ u.2 = 1} := by
  obtain ⟨P,β,h⟩ := disk_difference_rel c sc A B e emb int outside
  refine ⟨P,β,fun b hb r => Disk.restrict_rel (h b hb r) ?_⟩
  rintro _ hu ⟨z,_,rfl⟩
  exact hu.elim (int z).1 (int z).2

end SurfaceConcordance.Sphere
