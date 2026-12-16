module

public import Brunnian.Germs.Patch

/-!
# From the two ordinary signs to a motion of the pair

Center the tube coordinates by rotations. In the resulting hemisphere
both charts are graphs over the same four-plane. Apply the two-segment
motion argument to each of them using the projected differentials.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits Stereo
open scoped ContDiff

variable {X : Four} {K : Tubed X} {b k : V → V} {s : ℝ} {u v w : Space → V}

theorem Related.congr_right (h : Related K u v) (e : v =ᶠ[𝓝 0] w) : Related K u w := by
  obtain ⟨H,p,m⟩ := h
  refine ⟨H,p,?_⟩
  filter_upwards [m,e] with x hx he using ⟨hx.1,hx.2.trans he⟩

theorem belt_test (p : IsEmb k cap X.pts) (q : k '' belt = K.knot)
    {x : V} (hx : x ∈ cap) : k x ∈ K.knot ↔ x ∈ belt := by
  rw [← q]
  exact ⟨fun ⟨y,hy,e⟩ => (p.inj hy.1 hx e) ▸ hy,fun h => ⟨x,h,rfl⟩⟩

theorem patch_motion (ext : SupportedMarkedIsotopyExtension) (cx : X.Closed)
    (hs : s^2 = 1) (p : IsEmb k cap X.pts) (q : k '' belt = K.knot)
    {f : Space → V} (z : f 0 = pt 0 0 s 0 0)
    (sm : ∃ U, IsOpen U ∧ (0 : Space) ∈ U ∧ ContDiffOn ℝ ∞ f U)
    (sg : Signs s f) (h : ∀ᶠ x in 𝓝 (0 : Space), f x ∈ cap ∧
      (x.1 = 0 → f x ∈ belt)) :
    Related K ((k ∘ patch s) ∘ write) (k ∘ f) := by
  have cut : CutsDisk K (k ∘ patch s) := fun _ hx =>
    (belt_test p q (patch_maps hs hx)).trans (patch_core hs hx)
  obtain ⟨a,e⟩ := at_pole hs z sm sg h
  apply (a.related ext cx (p.comp (patch_embedding hs)) cut).congr_right
  filter_upwards [e] with x hx using congrArg k hx

theorem reference_plane (hs : s^2 = 1) :
    ∀ᶠ x in 𝓝 (0 : Space), localPoint s x ∈ cap ∧ (x.1 = 0 → localPoint s x ∈ belt) := by
  filter_upwards [local_inside hs] with x hx
  refine ⟨hx,fun h => ⟨hx,?_,?_⟩⟩
  · change 5/4 * (amp (r (write x)) * x.1.1) = 0
    simp [h]
  · change 5/4 * (amp (r (write x)) * x.1.2) = 0
    simp [h]

theorem DirectBall.oriented (h : DirectBall s K b) (ext : SupportedMarkedIsotopyExtension)
    (cx : X.Closed) (hs : s^2 = 1) (hb : IsEmb b (disk 4) X.pts) : OrientedBall s K b := by
  obtain ⟨cut,f,⟨U,o,z,sm,q⟩,sg⟩ := h
  have center : f 0 ∈ belt := by
    apply (belt_test K.emb (show K.tube '' belt = K.knot by rfl) (q 0 z).1).mp
    rw [(q 0 z).2,write_zero]
    exact (cut _ zero_disk).mpr ⟨rfl,rfl⟩
  obtain ⟨a,c,ctr⟩ := turn_transitive hs center
  let g := undo a c ∘ f
  let P := K.tube ∘ turn a c
  have ep : IsEmb P cap X.pts := K.emb.comp (turn_diff a c).toIsEmb
  have core : P '' belt = K.knot := by unfold P; rw [image_comp,turn_belt]; rfl
  have gz : g 0 = pt 0 0 s 0 0 := by
    have near : localPoint s 0 ∈ cap := (local_inside hs).self_of_nhds
    rw [pole hs] at near
    rw [show g 0 = undo a c (f 0) by rfl,← ctr,undo_turn a c near]
  have gsm : ContDiffOn ℝ ∞ g U := (undo a c).contDiff.comp_contDiffOn sm
  have gs : Signs s g := by
    obtain ⟨r,t⟩ := undo_determinants
      ((sm.contDiffAt (o.mem_nhds z)).differentiableAt (by simp)) a c
    unfold g
    rwa [Signs,r,t]
  have step (x) (hx : x ∈ U) : P (g x) = b (write x) := by
    change K.tube (turn a c (undo a c (f x))) = _
    rw [turn_undo a c (q x hx).1,(q x hx).2]
  have hg : ∀ᶠ x in 𝓝 (0 : Space), g x ∈ cap ∧ (x.1 = 0 → g x ∈ belt) := by
    obtain ⟨T,w,t,j⟩ := small_disk
    filter_upwards [o.eventually_mem z,w.eventually_mem t] with x hx xt
    have xg : g x ∈ cap := undo_maps a c (q x hx).1
    refine ⟨xg,fun e => (belt_test ep core xg).mp ?_⟩
    rw [step x hx,cut _ (j xt)]
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have m := patch_motion ext cx hs ep core gz ⟨U,o,z,gsm⟩ gs hg
  have n := patch_motion ext cx hs ep core (pole hs) (local_smooth hs)
    (reference_signs hs) (reference_plane hs)
  have r : Related K (centerChart s K ∘ write) (P ∘ localPoint s) := by
    obtain ⟨H,hp,w⟩ := turn_motion ext.plain cx K a c
    refine ⟨H,hp,?_⟩
    filter_upwards [local_inside hs] with x hx using ⟨K.emb.maps hx,w hx⟩
  obtain ⟨H,hp,w⟩ := (r.trans n.symm).trans m
  refine SignedBall.oriented ⟨cut,H,id,hp,adapted_id,?_⟩ ext cx hs hb
  filter_upwards [w,o.eventually_mem z] with x hx hu using hx.2.trans (step x hu)

end Brunnian.Germs
