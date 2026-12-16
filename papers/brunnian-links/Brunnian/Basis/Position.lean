module

public import Brunnian.Basis.Construct

/-!
# Simultaneous product position and the framing discrepancy

We match a specified family to the constructed one by realizing a single
automorphism and then moving all tubes together. Comparing the *whole*
tubes recovers the actual change of normal coordinates. This change is a
self-diffeomorphism of the solid handle, not just a boundary map.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function Set

variable {ι : Type} {s : ℕ} {X N : Four} {i : ι} {u : ι → V → V}

/-- A change of solid tube coordinates which preserves the core setwise. -/
structure Reframe where
  r : V → V
  solid : IsDiff r handle handle
  core : IsDiff r (sphere 1) (sphere 1)

theorem coordinates {f g : V → V} {L M : Region} (hf : IsEmb f handle L)
    (hg : IsEmb g handle M) (h : f '' handle = g '' handle)
    (h₀ : f '' sphere 1 = g '' sphere 1) :
    ∃ d : Reframe, EqOn f (g ∘ d.r) handle := by
  obtain ⟨a,ha,hag,hga⟩ := hg.onto_image.inverse_exists
  have hr : IsDiff (a ∘ f) handle handle := ha.comp (hf.on_image Subset.rfl h)
  have hc : IsDiff (a ∘ f) (sphere 1) (sphere 1) := by
    refine hr.toIsEmb.on_image core_subset ?_
    rw [image_comp,h₀,image_image]
    exact (image_congr (show EqOn (a ∘ g) id (sphere 1)
      from fun _ hx => hag (core_subset hx))).trans (image_id _)
  exact ⟨⟨a ∘ f,hr,hc⟩, fun x hx => (hga (h ▸ show f x ∈ f '' handle from ⟨x,hx,rfl⟩)).symm⟩

theorem preserves {f : V → V} {x : X.π} (h : Represents X f x) (d : Reframe) :
    Represents X (f ∘ d.r) x := by
  obtain ⟨C,j,e,hC,rfl,rfl⟩ := h
  have hr : IsDiff d.r C.pts C.pts := by rw [hC]; exact d.core
  let a := Emb.ofMap C C hr.toIsEmb
  let c := a.equiv (a.bijective hr)
  exact ⟨C,j.comp a,e.trans c.symm,hC,rfl,congrArg j.π (c.apply_symm_apply (e zGen))⟩

def Family.reframe (U : Family X ι) (d : ι → Reframe) : Family X ι where
  u j := U.u j ∘ (d j).r
  tubes := ⟨fun j => (U.tubes.emb j).comp (d j).solid.toIsEmb,
    fun j k hjk => by
      simp only [image_comp,(d j).solid.image,(d k).solid.image]
      exact U.tubes.disjoint hjk⟩
  b := U.b
  rep j := preserves (U.rep j) (d j)

/-- Product position with all the punctures and chart comparisons
specified. The remaining family retains its original parametrization. -/
structure Position (N X : Four) (s : ℕ) (u : ι → V → V) (i : ι) where
  S : Split N X s i
  d : Reframe
  left : EqOn (S.D.left ∘ S.P.t) (u i ∘ d.r) handle
  right : ∀ j : {j // j ≠ i}, EqOn (S.D.right ∘ S.W.u j) (u j.val) handle

theorem finalize (S : Split N X s i) (hu : Tubes handle X.pts u) {g : V → V}
    (hg : IsDiff g X.pts X.pts)
    (align : ∀ j, g '' (S.family j '' handle) = u j '' handle ∧
      g '' (S.family j '' sphere 1) = u j '' sphere 1) :
    Nonempty (Position N X s u i) := by
  have hl := align i
  rw [S.first,image_image,image_image] at hl
  obtain ⟨d,hd⟩ := coordinates (hg.toIsEmb.comp S.leftEmb) (hu.emb i) hl.1 hl.2
  have he (j : {j // j ≠ i}) : ∃ r : Reframe,
      EqOn (u j.val) ((g ∘ S.D.right ∘ S.W.u j) ∘ r.r) handle := by
    have h := align j.val
    rw [S.other j,image_image,image_image] at h
    exact coordinates (hu.emb _) (hg.toIsEmb.comp (S.rightEmb j)) h.1.symm h.2.symm
  choose r hr using he
  let T : Split N X s i := {
    P := S.P
    Z := S.Z
    closed := S.closed
    rest := S.rest
    W := S.W.reframe r
    D := S.D.post hg
    leftOff := S.leftOff
    rightOff := fun j => by
      change Disjoint (S.D.rightBall '' disk 4) ((S.W.u j ∘ (r j).r) '' handle)
      rw [image_comp,(r j).solid.image]
      exact S.rightOff j }
  exact ⟨⟨T,d,hd, fun j => (hr j).symm⟩⟩

theorem align [Finite ι] (H : PositionInputs) (hN : N.Closed) (hs : Subsingleton N.π)
    (hX : X.Closed) (h : WithHandles (s+1) N.pts X.pts) (S : Split N X s i)
    (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j))) :
    Nonempty (Position N X s u i) := by
  obtain ⟨c,hc⟩ := S.marked H.sums hX
  let α := c.symm.trans b
  obtain ⟨f,hf,hα⟩ := H.realize hN hs hX h (Nat.succ_pos s) α
  let a : Emb X X := ⟨f, α.toMonoidHom, hf.toIsEmb, hα⟩
  have ht : Tubes handle X.pts (fun j => f ∘ S.family j) := by
    refine ⟨fun j => (hf.on_inside 4).toIsEmb.comp ((S.tubes hX).emb j), ?_⟩
    intro j k hjk
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hj := (S.tubes hX).maps j hx
    have hk := (S.tubes hX).maps k hy
    exact disjoint_left.mp ((S.tubes hX).disjoint hjk) ⟨x,hx,rfl⟩ ⟨y,hy,hf.inj hk hj he⟩
  obtain ⟨g,hg,hgu⟩ := H.moveTubes ht hu (by
    intro j
    refine ⟨_, (hc j).map a, ?_⟩
    change Represents X (u j) (b (c.symm (c (FreeGroup.of j))))
    rw [c.symm_apply_apply]
    exact hb j)
  refine finalize S hu (hg.comp hf) (fun j => ?_)
  simpa only [image_comp] using hgu j

/-- Split off any prescribed member of an actual basis family. -/
theorem position [Finite ι] (H : PositionInputs) (hN : N.Closed) (hs : Subsingleton N.π)
    (hX : X.Closed) (h : WithHandles (s+1) N.pts X.pts) (i : ι)
    (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j))) :
    Nonempty (Position N X s u i) := by
  have hrank := rank H hs hX h b
  have hr := card_rest i
  obtain ⟨Z,hZ,hr',⟨D⟩⟩ := h
  obtain ⟨W⟩ := construct H hs hZ hr' (ι := {j // j ≠ i}) (by omega)
  obtain ⟨P⟩ := H.product
  obtain ⟨S⟩ := make_split H i P hZ hr' W D
  exact align H hN hs hX ⟨Z,hZ,hr',⟨D⟩⟩ S hu b hb

/-- Each marked circle is a product circle in a distinct summand. This
recursive statement displays the actual sum diagrams in the given space
and fixes the parametrizations of the complementary tubes at every step. -/
def ProductPosition (N : Four) : ℕ → {ι : Type} → Four → (ι → V → V) → Prop
  | 0, ι, X, _ => IsEmpty ι ∧ Diffeomorphic N.pts X.pts
  | s+1, _, X, u => ∃ i, ∃ T : Position N X s u i,
      ProductPosition N s T.S.Z T.S.W.u

theorem product_position [Finite ι] (H : PositionInputs) (hN : N.Closed)
    (hs : Subsingleton N.π) (hX : X.Closed) (h : WithHandles s N.pts X.pts)
    (hu : Tubes handle X.pts u) (b : FreeGroup ι ≃* X.π)
    (hb : ∀ j, Represents X (u j) (b (FreeGroup.of j))) :
    ProductPosition N s X u := by
  induction s generalizing ι X with
  | zero =>
    have hc := rank H hs hX h b
    refine ⟨?_, h⟩
    by_contra! hn
    exact (Nat.ne_of_gt Nat.card_pos) hc
  | succ s ih =>
    have hc := rank H hs hX h b
    obtain ⟨i⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card ι by omega)).1
    obtain ⟨T⟩ := position H hN hs hX h i hu b hb
    exact ⟨i,T,ih T.S.closed T.S.rest T.S.W.tubes T.S.W.b T.S.W.rep⟩

end Brunnian.Basis
