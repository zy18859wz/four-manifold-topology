module

public import Brunnian.Geometry.Fundamental

/-!
# The boundary and handle conditions in Section 2

The induced maps below use the path to the target basepoint in `Emb`.
No embedding is required to preserve chosen basepoints.
-/

@[expose] public section
noncomputable section

namespace Brunnian

/-- The boundary is diffeomorphic to the product and its inclusion is a
fundamental group isomorphism. In particular it is connected. -/
def BoundaryIso (A : Four) : Prop :=
  ∃ (D : Body 3) (i : Emb D A), D.pts = bd4 A.pts ∧ Diffeomorphic D.pts seam ∧
    i.f = id ∧ Function.Bijective i.π

/-- Condition (ii) of Theorem 2.1. -/
def IntoHandle (A : Four) : Prop :=
  ∃ (H : Four) (i : Emb A H), Diffeomorphic H.pts (int4 handle) ∧ Function.Bijective i.π

end Brunnian

