module

public import Brunnian.StandardDisk.Collar
public import Brunnian.Relative.DiskLink

/-!
# Agreement near the boundary

The identification of the two complements of the axis agrees with the
identity on an open neighborhood of the negative hemisphere. In the
original ball this gives an isotopy fixing a whole radial collar.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology KnotUnits

variable {m : ℕ} {L U : Link m} {a g : V → V}

def Link.InCollar (L U : Link m) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Isotopic false (collar r) L.component U.component

theorem Link.InCollar.relative (h : L.InCollar U) :
    Isotopic false (face 4) L.component U.component := by
  obtain ⟨_,_,hr,J,fix,he⟩ := h
  exact ⟨J,fun t _ hx => fix t _ (face_subset_collar hr hx),he⟩

theorem Link.InCollar.agree (h : L.InCollar U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, L.component i ∩ collar r = U.component i ∩ collar r := by
  obtain ⟨r,pos,hr,J,fix,he⟩ := h
  refine ⟨r,pos,hr,fun i => ?_⟩
  ext x
  rw [← he i]
  constructor
  · exact fun hx => ⟨⟨x,hx.1,fix 1 x hx.2⟩,hx.2⟩
  · rintro ⟨⟨y,hy,eq⟩,hx⟩
    exact ⟨(J.atTime 1).injective (eq.trans (fix 1 x hx).symm) ▸ hy,hx⟩

theorem Link.InCollar.boundary (h : L.InCollar U) (i : Fin m) :
    L.boundary i = U.boundary i := by
  obtain ⟨r,_,hr,e⟩ := h.agree
  have s := face_subset_collar hr
  exact Subset.antisymm (fun _ hx => ⟨((e i).le ⟨hx.1,s hx.2⟩).1,hx.2⟩)
    (fun _ hx => ⟨((e i).ge ⟨hx.1,s hx.2⟩).1,hx.2⟩)

theorem Link.InCollar.symm (h : L.InCollar U) : U.InCollar L := by
  obtain ⟨r,pos,hr,J,fix,he⟩ := h
  let K : TopologicalMotion 4 :=
    ⟨fun t => (J.atTime t).symm,fun x => (J.atTime 0).symm_apply_eq.mpr (J.start x).symm,
      J.continuous_inv,J.continuous,by simp,by simp⟩
  refine ⟨r,pos,hr,K,fun t x hx => (J.atTime t).symm_apply_eq.mpr (fix t x hx).symm,?_⟩
  intro i
  rw [← he i,← image_comp]
  exact (image_congr (fun y _ => (J.atTime 1).symm_apply_apply y)).trans (image_id _)

/-- Conjugate one topological identification of the positive hemisphere. -/
theorem near_motion (ha : IsDiff a (disk 4) Relative.plus) (hg : TopIso g Relative.plus Relative.plus)
    (near : ∃ W, IsOpen W ∧ Relative.equator ⊆ W ∧ EqOn g id (Relative.plus ∩ W)) :
    ∃ (r : ℝ) (J : TopologicalMotion 4), 0 < r ∧ r < 1 ∧ J.Fixes (collar r) ∧
      ∀ x, g (a (point x)) = a (point (J.atTime 1 x)) := by
  obtain ⟨b,hb,hl,hr⟩ := ha.inverse_exists
  obtain ⟨W,ho,sub,e⟩ := near
  let k : B 4 → V := a ∘ point
  have hk : Continuous k := ha.smooth.continuousOn.comp_continuous
    (point_embedding (by decide : 4 ≤ 10)).continuous (fun x => point_mem (by decide) x)
  have f : face 4 ⊆ k ⁻¹' W := fun x hx => sub ((face_of_chart ha).le
    (mem_image_of_mem a ((point_face (by decide : 3 < 10) x).mpr hx)))
  obtain ⟨r,pos,lt,s⟩ := exists_collar (ho.preimage hk) f
  have fix : EqOn (b ∘ g ∘ a) id (point '' collar r) := by
    rintro _ ⟨x,hx,rfl⟩
    have p := point_mem (by decide : 4 ≤ 10) x
    rw [comp_apply,comp_apply,e ⟨ha.maps p,s hx⟩,id_eq,hl p,id_eq]
  obtain ⟨J,j,q⟩ := collar_motion (hb.top.comp (hg.comp ha.top)) lt fix
  refine ⟨r,J,pos,lt,j,fun x => ?_⟩
  rw [← q x,comp_apply,comp_apply,hr (hg.maps (ha.maps (point_mem (by decide) x)))]

variable {M : Four} {K : Tubed M} {w : FreeGroup (Fin m)}
    {P D : LinkData (Fin m)} {c : Relative.StandardChart U.coordinates} {S : Satellite K w P D}

theorem near_match (h : Relative.InFront c S) (k : S.Matches g) :
    ∃ W, IsOpen W ∧ Relative.equator ⊆ W ∧ EqOn g id (Relative.plus ∩ W) := by
  obtain ⟨W,ho,hm,he⟩ := h.fixed
  have t := compact_handle.image_of_continuousOn S.tube.smooth.continuousOn
  refine ⟨W \ S.t '' handle,ho.sdiff t.isClosed,fun x hx =>
    ⟨hm hx.2,fun a => (h.north a).2 hx.2⟩,fun x hx => ?_⟩
  have p := Relative.plus_sub hx.1
  exact (k.outside ⟨p,fun a => hx.2.2 (image_mono inside_subset a)⟩).trans (he ⟨p,hx.2.1⟩)

theorem in_collar (e : L.coordinates = c.cut D) (h : Relative.InFront c S) (k : S.Matches g) :
    L.InCollar U := by
  obtain ⟨r,J,pos,lt,f,eq⟩ := near_motion c.diff (h.matches_upper k) (near_match h k)
  apply Link.InCollar.symm
  refine ⟨r,pos,lt,J,f,fun i => ?_⟩
  apply (point_inj (by decide : 4 ≤ 10)).image_injective
  apply (c.diff.inj.image_eq_image_iff (image_subset (by decide) _) (L.coordinates_subset i)).mp
  rw [e,c.cut_image,← h.matches_front standard_shapes.capFace k,← c.image]
  change c.chart '' (point '' (J.atTime 1 '' U.component i)) =
    g '' (c.chart '' (point '' U.component i))
  simp only [← image_comp]
  exact image_congr fun x _ => (eq x).symm

end Brunnian.StandardDisk
