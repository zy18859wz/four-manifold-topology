module

public import Brunnian.Background.Filling
public import Brunnian.Background.VanKampen
public import Brunnian.Geometry.SmallBall
public import Brunnian.Geometry.InsideConnected

/-! # Existence of connected sums with prescribed parametrized summing balls -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits Partner

theorem sum_at_balls (f : SmoothReplacement) {X Y : Four} (cx : X.Closed) (cy : Y.Closed)
    {a b : V → V} (ha : IsEmb a (disk 4) (int4 X.pts)) (hb : IsEmb b (disk 4) (int4 Y.pts)) :
    ∃ (Z : Four) (D : SumDiagram X.pts Y.pts Z.pts), Z.Closed ∧ D.leftBall = a ∧
      D.rightBall = b := by
  obtain ⟨A,hA⟩ := standard_disks.model
  have ia : IsEmb a A.pts (int4 X.pts) := by rw [hA]; exact ha
  have ib : IsEmb b A.pts (int4 Y.pts) := by rw [hA]; exact hb
  let e := Emb.ofMap A X (emb_region ia)
  let s := Emb.ofMap A Y (emb_region ib)
  have ca : A.Compact := by rw [Body.Compact,hA]; exact standard_shapes.diskCpt
  have fa : bd4 A.pts = sphere 3 := by rw [hA,standard_shapes.diskFace]
  obtain ⟨S,hs,_⟩ := sphere_body (n := 3) (by decide) (by decide)
  have face : IsConnected (bd4 A.pts) := by rw [fa,← hs]; exact S.isConnected
  obtain ⟨T,hT,_⟩ := standard_excision_cut s ca ib.maps face
  change T.pts = Y.pts \ b '' int4 A.pts at hT
  rw [hA] at hT
  obtain ⟨_,ct,ft⟩ := FixedGluing.puncture_facts standard_round_inputs cy hb
  unfold punctured at ct ft
  rw [← hT] at ct ft
  have mark : IsDiff b (bd4 A.pts) (bd4 T.pts) := by
    rw [fa,ft]
    exact hb.onto_image.restrict_image (sphere_disk_subset _)
  obtain ⟨Z,g,r,t⟩ := f e ca ct ia.maps b mark
  have h₁ : IsEmb r (punctured X.pts a) Z.pts := by
    rw [punctured,← hA]
    exact emb_target t.outside.toIsEmb sdiff_subset
  have h₂ : IsEmb g.f (punctured Y.pts b) Z.pts := by rw [punctured,← hT]; exact g.emb
  have cov := t.cover
  change r '' (X.pts \ a '' int4 A.pts) ∪ g.f '' T.pts = _ at cov
  rw [hA,hT] at cov
  refine ⟨Z,⟨a,b,r,g.f,ha,hb,h₁,h₂,cov,?_⟩,t.closed ia.maps cx ct,rfl,rfl⟩
  intro x hx y hy
  have hx' : x ∈ X.pts \ e.f '' int4 A.pts := by rw [hA]; exact hx
  rw [t.overlap hx' (hT.ge hy),fa]
  rfl

theorem interior_ball (X : Four) : ∃ a, IsEmb a (disk 4) (int4 X.pts) := by
  obtain ⟨x,hx⟩ := X.connected_inside.nonempty
  obtain ⟨U,ho,he⟩ := Partner.relative_inside (Subset.rfl : X.pts ⊆ X.pts) X.manifold
  obtain ⟨a,ha⟩ := small_ball (X := X.pts) ho ⟨x,(he.le hx).2,hx⟩
  rw [inter_comm,← he] at ha
  exact ⟨_,ha⟩

theorem standard_sum_exists (f : SmoothReplacement) (X Y : Four) (cx : X.Closed) (cy : Y.Closed) :
    ∃ Z : Four, Z.Closed ∧ IsSum X.pts Y.pts Z.pts := by
  obtain ⟨_,a⟩ := interior_ball X
  obtain ⟨_,b⟩ := interior_ball Y
  obtain ⟨Z,D,cz,_⟩ := sum_at_balls f cx cy a b
  exact ⟨Z,cz,⟨D⟩⟩

end Brunnian
