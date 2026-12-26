// Run with node test-proof-map.cjs. No browser or installed packages required.
const assert = require('node:assert/strict');
global.window = {};
global.document = {getElementById: () => ({})};
require('./proof-map.js');
const graph = {
  nodes: ['a','b','c','reading'].map(id => ({id})),
  edges: [{src:'a',dst:'b',kind:'MP_DEPENDS'}],
  routes: [{steps:['a','reading','c']}]
};
graph.nodes[2].dependsOn = ['b'];
const load = () => window.ProofMap(graph, {}, 'test');
const first = load();
assert.equal(first.links.size,2);
assert.equal(first.rank('c'),2);
const dist = first.distances('a',new Set(first.adj.keys()));
assert.equal(dist.get('c'),2);
assert(!dist.has('reading'));
graph.nodes.push({id:'new',dependsOn:['c']});
const updated = load();
assert.equal(updated.rank('new'),3);
assert(updated.adj.get('c').has('new'));
graph.nodes[1].dependsOn = ['c'];
const cycle = load();
assert.equal(cycle.rank('c'),cycle.rank('b'));
assert.equal(cycle.rank('new'),2);
