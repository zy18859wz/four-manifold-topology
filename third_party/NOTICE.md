# Third-party code

Apache License 2.0 applies to the author's rights in the original software. Third-party code retains its upstream licenses and attribution notices. Rights in the manuscript and other documentary materials remain with their respective rights holders unless separately licensed.

The sources credited to the Tau Ceti contributors come from `TauCetiProject/TauCeti` at `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`; the sources credited to OpenAI come from `openai/math` at `231fff3d84657fd4e36282e32c099d048bbe6b68`. Their license texts and the source attribution register accompany this notice. Original copyright and author notices in the Lean files are unchanged.

- `papers/embedded-surfaces/OAI/AlgebraicTopology/VanKampen/Paths.lean` adapts the upstream OpenAI module to use Mathlib's explicit conversions between loops and fundamental-group elements.
- `papers/embedded-surfaces/SingularSquare.lean` adapts the coordinate machinery of `TauCeti/AlgebraicTopology/Homotopy/Hurewicz/One/Basic.lean` and adds the four-sided boundary calculation.

See `sources.tsv` for file-level attribution, upstream revisions and licenses.
