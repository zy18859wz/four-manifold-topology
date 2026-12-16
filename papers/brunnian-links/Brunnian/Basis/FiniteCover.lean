module

public import Brunnian.Basis.Cut

/-!
# Finite covers of a connected sum of copies of S¹ × S³

Lemma 2.2(i). Instead of pulling a double back along its fold, lift a
self-indexing Morse function to the cover. Its lower and upper halves each
have `d` zero handles, `dm` one handles, and no other handles. Cancel the
redundant zero handles, then match the halves to those of the target
connected sum and correct the gluing by Laudenbach–Poénaru.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {X Y U W : Region} {f : V → V} {A B : Four} {m d : ℕ}

/-- Postcompose the two punctured summand embeddings, without changing either ball. -/
def SumDiagram.post (D : SumDiagram X Y U) (hf : IsDiff f U W) : SumDiagram X Y W where
  leftBall := D.leftBall
  rightBall := D.rightBall
  left := f ∘ D.left
  right := f ∘ D.right
  first := D.first
  second := D.second
  inl := hf.toIsEmb.comp D.inl
  inr := hf.toIsEmb.comp D.inr
  cover := by rw [image_comp, image_comp, ← image_union, D.cover, hf.image]
  overlap x hx y hy := (hf.inj.eq_iff (D.inl.maps hx) (D.inr.maps hy)).trans (D.overlap x hx y hy)

theorem WithHandles.post {N : Region} (h : WithHandles m N X) (k : Diffeomorphic X Y) :
    WithHandles m N Y := by
  cases m with
  | zero => exact Diffeomorphic.trans h k
  | succ m =>
    obtain ⟨Z, hc, hz, ⟨D⟩⟩ := h
    obtain ⟨f, hf⟩ := k
    exact ⟨Z, hc, hz, ⟨D.post hf⟩⟩

namespace Morse

/-- A diffeomorphism is a local diffeomorphism in the relative topology. -/
theorem local_of_diff (hf : IsDiff f X Y) : LocalDiffOn f X Y :=
  fun _ _ => ⟨univ, univ, isOpen_univ, isOpen_univ, trivial, by simpa using hf⟩

def transfer (hf : IsDiff f X Y) (F : Atlas Y) : Atlas X where
  height := F.height ∘ f
  index := F.index ∘ f
  normal _ hx := (F.normal _ (hf.maps hx)).pull (local_of_diff hf) hx

theorem count_transfer (hf : IsDiff f X Y) {F : Atlas Y} {k : Fin 5} {n : ℕ}
    (h : F.Count k n) : (transfer hf F).Count k n := by
  obtain ⟨e⟩ := h
  let i : (transfer hf F).Critical k ≃ F.Critical k :=
    hf.homeo.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  exact ⟨i.trans e⟩

theorem counts_transfer (hf : IsDiff f X Y) {F : Atlas Y} {a b c e : ℕ}
    (h : F.Counts a b c e) : (transfer hf F).Counts a b c e :=
  ⟨count_transfer hf h.bottom, count_transfer hf h.lower,
    fun _ hx => h.noMiddle _ (hf.maps hx),
    count_transfer hf h.upper, count_transfer hf h.top⟩

/-- All the local models in the atlas are genuine open charts. -/
theorem Atlas.no_boundary (F : Atlas X) : bd4 X = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx, hnot⟩
  obtain ⟨U, W, hU, hW, hxu, c, hc, _, _⟩ := F.normal x hx
  exact hnot ⟨hx, U, W, hU, hW, hxu, c, hc⟩

def Model (X : Region) (n : ℕ) : Prop :=
  Orientable X ∧ ∃ F : Atlas X, F.Counts 1 n n 1

end Morse

/-- Classical Morse and covering inputs. The two heights are the round height
on the sphere and the sum of a height of range [0,1] with one of range [0,3]
on the product. The connected-sum operation deletes one maximum and one
minimum, then orders the remaining handles by index. -/
structure MorseInputs : Prop extends Morse.CutInputs where
  fourSphere : ∃ S : Four, S.pts = sphere 4 ∧ S.Closed ∧ Morse.Model S.pts 0
  circleSphere : ∃ P : Four, P.pts = product13 ∧ P.Closed ∧ Morse.Model P.pts 1
  sumExists : ∀ (X Y : Four), X.Closed → Y.Closed →
    ∃ Z : Four, Z.Closed ∧ IsSum X.pts Y.pts Z.pts
  sumHeight : ∀ {X Y Z : Four}, X.Closed → Y.Closed → Z.Closed →
    Orientable X.pts → Orientable Y.pts → IsSum X.pts Y.pts Z.pts →
    ∀ {a b c e : ℕ} {F : Morse.Atlas X.pts} {G : Morse.Atlas Y.pts},
      F.Counts 1 a b 1 → G.Counts 1 c e 1 →
      Orientable Z.pts ∧ ∃ L : Morse.Atlas Z.pts, L.Counts 1 (a+c) (b+e) 1
  compactCover : ∀ {X Y : Four} (q : Cover X Y), q.FinitelySheeted → Y.Compact → X.Compact
  pullOrient : ∀ {X Y : Four} {f : V → V}, LocalDiffOn f X.pts Y.pts →
    Orientable Y.pts → Orientable X.pts

namespace Morse

/-- A standard comparison manifold of every genus. -/
theorem exists_j (H : MorseInputs) (m : ℕ) : ∃ J : Four, IsJ m J := by
  induction m with
  | zero =>
    obtain ⟨S, hs, hc, _⟩ := H.fourSphere
    exact ⟨S, hc, by rw [WithHandles, hs]⟩
  | succ m ih =>
    obtain ⟨Y, hy, h⟩ := ih
    obtain ⟨P, hp, hc, _⟩ := H.circleSphere
    obtain ⟨Z, hz, hsum⟩ := H.sumExists P Y hc hy
    rw [hp] at hsum
    exact ⟨Z, hz, Y, hy, h, hsum⟩

theorem of_j (H : MorseInputs) (h : IsJ m A) : Model A.pts m := by
  induction m generalizing A with
  | zero =>
    obtain ⟨S, hs, _, ho, F, hf⟩ := H.fourSphere
    have e : Diffeomorphic S.pts A.pts := hs.symm ▸ (show Diffeomorphic (sphere 4) A.pts from h.2)
    obtain ⟨f, he⟩ := e.symm
    exact ⟨H.pullOrient (local_of_diff he) ho, transfer he F, counts_transfer he hf⟩
  | succ m ih =>
    obtain ⟨Y, hc, hy, hsum⟩ := h.2
    obtain ⟨oy, F, hf⟩ := ih ⟨hc, hy⟩
    obtain ⟨P, hp, cp, op, G, hg⟩ := H.circleSphere
    rw [← hp] at hsum
    obtain ⟨ox, L, hl⟩ := H.sumHeight cp hc h.1 op oy hsum hg hf
    exact ⟨ox, L, by simpa only [Nat.add_comm 1] using hl⟩

end Morse

/-- Lemma 2.2(i), with the count written using natural subtraction only at
the end. The first conclusion forces degree one in the case of the 4-sphere. -/
theorem cover_isJ_bound (H : MorseInputs) (p : Cover A B) (hp : p.Degree d) (hB : IsJ m B) :
    d ≤ d*m + 1 ∧ IsJ (1 + d*m - d) A := by
  obtain ⟨ob, F, hf⟩ := Morse.of_j H hB
  have ca : A.Closed :=
    ⟨H.compactCover p ⟨d, hp⟩ hB.1.1, (Morse.pull p F).no_boundary⟩
  have oa := H.pullOrient p.localDiff ob
  have counts := Morse.counts_pull p F hp hf
  rw [Nat.mul_one] at counts
  obtain ⟨Z, hz⟩ := Morse.exists_j H (1 + d*m - d)
  obtain ⟨oz, L, hl⟩ := Morse.of_j H hz
  obtain ⟨hle, hd⟩ := Morse.compare H.toCutInputs ca oa hz.1 oz counts hl (p.degree_pos hp)
  exact ⟨hle, ca, WithHandles.post hz.2 hd.symm⟩

theorem cover_isJ (H : MorseInputs) (p : Cover A B) (hp : p.Degree d) (hB : IsJ m B) :
    IsJ (1 + d*m - d) A :=
  (cover_isJ_bound H p hp hB).2

theorem cover_isJ_zero (H : MorseInputs) (p : Cover A B) (hp : p.Degree d) (hB : IsJ 0 B) :
    d = 1 ∧ IsJ 0 A := by
  obtain ⟨hle, ha⟩ := cover_isJ_bound H p hp hB
  have := p.degree_pos hp
  have hd : d = 1 := by omega
  exact ⟨hd, by simpa [hd] using ha⟩

theorem cover_isJ_pos (H : MorseInputs) (p : Cover A B) (hp : p.Degree d)
    (hB : IsJ m B) (hm : 0 < m) : IsJ (1 + d*(m-1)) A := by
  have h := cover_isJ H p hp hB
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa [Nat.mul_succ, ← Nat.add_assoc] using h

end Brunnian
