let
  marker = "__includeElement";
  decode =
    vocabulary: source: pos: elem:
    let
      value = elem.${marker};
      alternatives = builtins.tryEval (if builtins.isAttrs value then builtins.attrNames value else [ ]);
      names = if alternatives.success then alternatives.value else [ ];
      tag = builtins.head names;
      valid = builtins.tryEval (
        builtins.attrNames elem == [ marker ]
        && builtins.length names == 1
        && tag != ""
        && builtins.isAttrs vocabulary
        && vocabulary ? ${tag}
        && builtins.isAttrs vocabulary.${tag}
        && builtins.attrNames vocabulary.${tag} == [ ]
      );
    in
    if valid.success && valid.value then
      {
        kind = "element";
        inherit tag pos;
      }
    else
      throw "gen-aspects: ${source}, include position ${builtins.concatStringsSep "." (map toString pos)}: invalid or unsupported __includeElement alternatives ${builtins.toJSON names}, fields ${builtins.toJSON (builtins.attrNames elem)}";
in
{
  inherit marker decode;
  judge =
    vocabulary: source: pos: elem:
    if elem ? ${marker} then decode vocabulary source pos elem else null;
  make =
    vocabulary: tag: payload:
    if !builtins.isString tag || builtins.hasContext tag then
      throw "gen-aspects: invalid __includeElement tag"
    else
      let
        elem.${marker}.${tag} = payload;
      in
      builtins.seq (decode vocabulary "constructor" [ ] elem) elem;
}
