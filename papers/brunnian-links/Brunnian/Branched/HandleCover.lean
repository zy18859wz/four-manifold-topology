module

public import Brunnian.Branched.Uniqueness

/-!
# Connected finite covers of the solid handle

Smooth local inversion upgrades the homeomorphism of covers over the
same base to a diffeomorphism. Applying it to the explicit product
power map identifies the total space. We then show that a cap in any
closed connected source with such exterior gives a standard sphere,
including an arbitrary identification of the product boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Set Function

variable {X X' Y M : Four} {d : ℕ} {l v : V → V}

theorem diff_of_square (p : Cover X Y) (p' : Cover X' Y)
    (hl : TopIso l X.pts X'.pts) (he : EqOn (p'.f ∘ l) p.f X.pts) :
    IsDiff l X.pts X'.pts := by
  obtain ⟨r,hr,hrl,hlr⟩ := hl.inverse_exists
  have hle := p'.localDiff.smooth_lift hl.maps hl.continuous (p.localDiff.smooth.congr he)
  have hre : EqOn (p.f ∘ r) p'.f X'.pts := fun x hx =>
    (he (hr.maps hx)).symm.trans (congrArg p'.f (hlr hx))
  have hs := p.localDiff.smooth_lift hr.maps hr.continuous (p'.localDiff.smooth.congr hre)
  exact ⟨⟨hl.maps,hle,r,hrl,hs.mono hl.maps.image_subset⟩,hl.onto⟩

theorem same_degree (p : Cover X Y) (p' : Cover X' Y)
    (hp : p.Degree d) (hp' : p'.Degree d) (e : Zed ≃* Y.π) :
    ∃ f, IsDiff f X.pts X'.pts ∧ EqOn (p'.f ∘ f) p.f X.pts := by
  let : NeZero d := ⟨(p.degree_pos hp).ne'⟩
  obtain ⟨x,hx,h⟩ := p'.onto (p.maps X.base.property)
  obtain ⟨f,hf,he,_⟩ := cyclic_equivalence classification p p' hp hp' e (IsDiff.id _).top
    X.base.property hx h
  exact ⟨f,diff_of_square p p' hf he,he⟩

/-- The cover itself is smoothly equivalent to the normal-coordinate
power cover. This includes degree one. -/
theorem cover_handle (H : Sources) (p : Cover X Y) (hp : p.Degree d)
    (a : V → V) (ha : IsDiff a handle Y.pts) :
    ∃ f, IsDiff f X.pts handle ∧ EqOn (a ∘ normalPower d ∘ f) p.f X.pts := by
  obtain ⟨C,hC⟩ := H.standard.model
  have hd := (p.degree_pos hp).ne'
  have cover : SmoothCoverOn d (a ∘ normalPower d) C.pts Y.pts := by
    rw [hC]
    exact ((normal_power_cover hd).pullback handle_subset handle_subset
      (fun _ _ => power_handle hd)).post ha
  obtain ⟨q,hq,hdeg⟩ := cover.pointed
  obtain ⟨e⟩ := cyclic_exterior H Y (Diffeomorphic.symm ⟨_,ha⟩)
  obtain ⟨f,hf,he⟩ := same_degree p q hp hdeg e
  rw [hC] at hf
  rw [hq] at he
  exact ⟨f,hf,he⟩

theorem cover_diffeomorphic (H : Sources) (p : Cover X Y) (hp : p.Degree d)
    (hY : Diffeomorphic Y.pts handle) : Diffeomorphic X.pts handle := by
  obtain ⟨a,ha⟩ := hY.symm
  obtain ⟨f,hf,_⟩ := cover_handle H p hp a ha
  exact ⟨f,hf⟩

theorem cut_cap (P : LinkInputs) (hM : M.Closed) (hv : IsEmb v cap (int4 M.pts)) :
    ∃ X : Four, X.pts = M.pts \ v '' int4 cap ∧ bd4 X.pts = v '' seam := by
  have t : Tubes cap M.pts (fun _ : Unit => v) :=
    ⟨fun _ => hv,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨X,_,hX,_,_,he⟩ := P.cut hM t
  exact ⟨X,by simpa only [drill_single] using hX,by simpa only [iUnion_const] using he⟩

/-- Filling any handle exterior by a cap gives a standard four-sphere.
The mismatch on the seam extends over the solid handle. -/
theorem sphere_of_handle (H : Inputs) (hM : M.Closed) (hv : IsEmb v cap (int4 M.pts))
    (hE : Diffeomorphic (M.pts \ v '' int4 cap) handle) :
    Diffeomorphic M.pts (sphere 4) := by
  obtain ⟨R⟩ := H.round
  obtain ⟨E,hE',hb⟩ := cut_cap H.links hM hv
  obtain ⟨k,hk⟩ := hE
  have ht : IsDiff k (v '' seam) seam := by
    rw [hE'] at hb
    have he : IsDiff k (bd4 (M.pts \ v '' int4 cap)) (bd4 handle) := hk.on_edge 4
    rwa [hb,H.shapes.handleFace] at he
  obtain ⟨g,hg,he⟩ := H.extension (k ∘ v) (ht.comp (hv.on_image Basis.seam_cap rfl))
  obtain ⟨r,hr,hrg,_⟩ := hg.inverse_exists
  have hs (z : V) (hz : z ∈ bd4 cap) : (R.other ∘ r ∘ k) (v z) = R.c z := by
    rw [H.shapes.capFace] at hz
    change R.other (r ((k ∘ v) z)) = _
    rw [← he hz,hrg (Basis.seam_handle hz),R.equator hz]
  obtain ⟨l,hl,_⟩ := Basis.fill H.attach M.manifold R.S.manifold H.shapes.capMan
    H.shapes.capCpt hv R.emb (R.exterior.comp (hr.comp hk)) hs
  exact ⟨l,R.pts ▸ hl⟩

end Brunnian.Branched
