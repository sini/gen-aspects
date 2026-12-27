let
  decode =
    vocabulary: source: pos: elem:
    let
      tag = elem.tag or null;
      valid = builtins.tryEval (
        builtins.attrNames elem == [
          "__includeElement"
          "payload"
          "tag"
        ]
        && builtins.isString tag
        && !(builtins.hasContext tag)
        && tag != ""
        && builtins.isAttrs vocabulary
        && vocabulary ? ${tag}
        && builtins.isAttrs vocabulary.${tag}
        && builtins.attrNames vocabulary.${tag} == [ ]
      );
      where =
        if pos == [ ] then
          "gen-aspects.mkIncludeElement"
        else
          "gen-aspects: ${source}, include position ${builtins.concatStringsSep "." (map toString pos)}";
      name = builtins.tryEval (
        if builtins.isString tag && !(builtins.hasContext tag) then builtins.toJSON tag else "<invalid>"
      );
    in
    if valid.success && valid.value then
      {
        kind = "element";
        inherit tag pos;
      }
    else
      throw "${where}: invalid or unsupported __includeElement tag ${
        if name.success then name.value else "<invalid>"
      }, fields ${builtins.toJSON (builtins.attrNames elem)}";
in
{
  inherit decode;
  make =
    vocabulary: tag: payload:
    let
      elem = {
        __includeElement = true;
        inherit tag payload;
      };
    in
    builtins.seq (decode vocabulary null [ ] elem) elem;
}
