elem:
builtins.isAttrs elem
&& builtins.elem (elem._type or null) [
  "if"
  "merge"
  "override"
  "order"
]
