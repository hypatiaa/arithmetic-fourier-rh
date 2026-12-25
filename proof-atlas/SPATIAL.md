# Spatial atlas

Open index.html?layout=spatial#all or liu-minimal/index.html?layout=spatial&scope=full. Positions are calculated on the first Spatial draw from the loaded snapshot, then cached for orbit and zoom. The old xyz fields are ignored. Neither distance nor depth measures proof strength.

For new nodes, supply an id and the usual atlas metadata. Add dependsOn as a list of prerequisite node IDs when known. In the minimal snapshot MP_DEPENDS also supplies recorded dependencies. Solid blue marks those links. Dotted blue marks source references. Other atlas edges, including comparisons and reading order, guide placement more weakly. Unlinked nodes remain visible. No coordinate edits are needed. Layered still uses layout2d.

To refresh the optional source index after editing est-catalog.js, run python build-spatial.py /path/to/public/FVLT from this public checkout. Include spatial-refs.js in the publication and bump its query string in both HTML files. The script matches public source hashes, scans indented declaration continuations for unambiguous names in the same file or a directly imported sibling, and skips unmatched files. These lexical hints can miss implicit dependencies or misread local names. They are not a Lean kernel trace. Only catalog records present in a given view yield links in that view.

The layout groups strongest neighbors first, seeds groups deterministically by ID, then relaxes springs with local collision avoidance. Resizing and spinning only reproject the cached positions. Loading an updated atlas rebuilds the layout. No graph data is sent to a layout service.
