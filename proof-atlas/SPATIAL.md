# Following a proof across the atlas

In All paths, click or tap once to highlight a path in place. Double-click or double-tap to open it. You can also use the path list.

Choose a theorem, then open **Connections** below the map. **Uses** goes toward prerequisites. **Used by** goes toward results that refer to this theorem. **Other atlas links** includes comparisons and reading steps. To change sections, choose a path under **Continue along a path**. At the end of a path you can retrace its previous step. Follow links retain the selected path in the URL and support browser Back.

Both editions build all three layouts from the same graph rules applied to their own snapshots. **Nearby** focuses on the selected node, its direct neighbors and adjacent reading steps. Where no proof links exist, it shows contextual neighbors. Switch Nearby off to return to the current scope. On phones this focus opens automatically for large selections and when a step connects outside its path.

- **Layered** groups cycles before ordering prerequisites. Read down on a tall canvas or right on a wide one.
- **Spatial** uses deterministic springs, with weaker attraction for contextual links.
- **Radial** counts undirected proof links within the visible selection. Nodes outside the component occupy a separate outer region.

Neither distance nor depth measures proof strength. A source reference is a navigation aid. Check the pinned theorem for hypotheses.

For new nodes, supply an id and the usual atlas metadata. Add dependsOn as a list of prerequisite node IDs when known. In the minimal snapshot MP_DEPENDS also supplies recorded dependencies. Solid blue marks those links. Dotted blue marks source references. Other atlas edges, including comparisons and reading order, guide placement more weakly. Unlinked nodes remain visible. No coordinate edits are needed.

To refresh the optional source index after editing est-catalog.js, run python build-spatial.py /path/to/public/FVLT from this public checkout. Include spatial-refs.js in the publication and bump its query string in both HTML files. The script matches public source hashes, scans indented declaration continuations for unambiguous names in the same file or a directly imported sibling, and skips unmatched files. These lexical hints can miss implicit dependencies or misread local names. They are not a Lean kernel trace. Only catalog records present in a given view yield links in that view.

Loading a new snapshot recomputes the graph and layout locally. Include a path containing each navigable new node. No layout service or saved coordinates are required.
