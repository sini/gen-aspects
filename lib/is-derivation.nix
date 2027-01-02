# A derivation, by ADR-0034's term: `outPath` present, tested first so that `type` is forced only there and `outPath`
# never is. It is a value carried whole and no aspect position, at any depth, as nixpkgs' `anything` carries a
# string-coercible set; its `out` is itself.
v: v ? outPath && (v.type or null) == "derivation"
