module

public import Brunnian.Association.Main
public import Brunnian.Basis.PunctureUnit
public import Brunnian.Background.SphereDisks

/-!
# Literal and iterated decompositions by product summands

Reverse the preceding association by swapping factors. In the initial case
remove a punctured round sphere using the full parametrized cutting ball.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {P Q N Y X J : Four} {s : ℕ}

theorem IsSum.post {A B U W : Region} (h : IsSum A B U) (e : Diffeomorphic U W) :
    IsSum A B W := by
  obtain ⟨d⟩ := h
  obtain ⟨f,hf⟩ := e
  exact ⟨d.post hf⟩

theorem IsSum.swap (h : IsSum P.pts Q.pts X.pts) : IsSum Q.pts P.pts X.pts := by
  obtain ⟨d⟩ := h
  exact ⟨FixedGluing.swap d⟩

theorem IsSum.unassociate (r : SmoothReplacement) (m : Basis.BallMotion)
    (a : Basis.CollarExtension) (cn : N.Closed) (cq : Q.Closed) (cy : Y.Closed) (cx : X.Closed)
    (d : IsSum Y.pts N.pts X.pts) (e : IsSum P.pts Q.pts Y.pts) :
    ∃ Z : Four, Z.Closed ∧ IsSum Q.pts N.pts Z.pts ∧ IsSum P.pts Z.pts X.pts := by
  obtain ⟨Z,cz,h,k⟩ := d.swap.associate r m a cn cq cy cx e.swap
  exact ⟨Z,cz,h.swap,k.swap⟩

/-- A single sum with J can always be expanded to an iterated sum,
even when the chosen J is not equal to a fixed model in coordinates. -/
theorem WithHandles.of_sum (r : SmoothReplacement) (m : Basis.BallMotion)
    (a : Basis.CollarExtension) (p : Basis.SpherePuncture)
    (cn : N.Closed) (cx : X.Closed) (h : IsJ s J) (d : IsSum J.pts N.pts X.pts) :
    WithHandles s N.pts X.pts := by
  induction s generalizing X J with
  | zero =>
    obtain ⟨t⟩ := d.swap
    exact t.eliminate_right p a N.manifold X.manifold (Diffeomorphic.symm h.2)
      (by rw [Basis.closed_int cx]; exact t.inr.maps)
  | succ s ih =>
    obtain ⟨Q,cq,k,e⟩ := h.2
    obtain ⟨P,hP,_⟩ := product_body
    have g : IsSum P.pts Q.pts J.pts := by rw [hP]; exact e
    obtain ⟨Z,cz,z,w⟩ := d.unassociate r m a cn cq h.1 cx g
    exact ⟨Z,cz,ih cz ⟨cq,k⟩ z,by rw [← hP]; exact w⟩

theorem withHandles_iff_sum (r : SmoothReplacement) (D : Disks.Parametrized)
    (b : SupportedBoundaryGerm) (hn : N.Closed) (hx : X.Closed) :
    WithHandles s N.pts X.pts ↔ ∃ J : Four, IsJ s J ∧ IsSum J.pts N.pts X.pts := by
  refine ⟨WithHandles.separate r D b hn hx,?_⟩
  rintro ⟨J,h,d⟩
  exact WithHandles.of_sum r (Disks.standard_ball_motion D) (standard_attachment b)
    (standard_puncture (standard_sphere_disks D)) hn hx h d

end Brunnian
